import cv2
import numpy as np
import math
import sys
import argparse
import tkinter as tk
from tkinter import ttk, filedialog

# --- CONFIGURATION ---
CELL_PIXELS = 40
MAX_MAZE_DIM = 32


def load_image_safe(path):
    """Loads an image safely, including Windows paths with special characters."""
    img = cv2.imread(path)
    if img is None:
        try:
            data = np.fromfile(path, dtype=np.uint8)
            img = cv2.imdecode(data, cv2.IMREAD_COLOR)
        except Exception:
            img = None
    return img


def get_contrast_channel(img):
    """Extracts the Red channel in BGR to maximize wall-to-floor contrast."""
    if len(img.shape) == 3 and img.shape[2] == 3:
        return img[:, :, 2]
    return img


def get_centered_maze_corners(image):
    """Places initial 4 corner markers directly over the central maze square."""
    h, w = image.shape[:2]
    cx, cy = w / 2.0, h / 2.0
    half_side = min(w, h) * 0.42

    return np.array(
        [
            [cx - half_side, cy - half_side],
            [cx + half_side, cy - half_side],
            [cx + half_side, cy + half_side],
            [cx - half_side, cy + half_side],
        ],
        dtype="float32",
    )


def default_goal_cells(rows, cols):
    """Returns the standard 4 central goal cells for any maze dimensions."""
    r1 = max(0, (rows - 1) // 2)
    c1 = max(0, (cols - 1) // 2)
    r2 = min(rows - 1, r1 + 1)
    c2 = min(cols - 1, c1 + 1)
    return {(r1, c1), (r1, c2), (r2, c1), (r2, c2)}


def apply_lens_undistort(img, slider_val):
    """Applies radial lens distortion correction based on slider value."""
    if slider_val < 500:
        k1 = (slider_val - 500) / 500.0
    else:
        k1 = (slider_val - 500) / 1666.6

    h_orig, w_orig = img.shape[:2]
    if abs(k1) > 0.001:
        zoom_comp = 1.0 + 0.6 * k1
        focal_length = max(w_orig, h_orig) * 1.1 * zoom_comp
        K = np.array(
            [[focal_length, 0, w_orig / 2.0], [0, focal_length, h_orig / 2.0], [0, 0, 1.0]],
            dtype=np.float32,
        )
        dist = np.array([k1, 0, 0, 0, 0], dtype=np.float32)
        return cv2.undistort(img, K, dist)
    return img.copy()


def get_birdseye_view_from_points(image, pts, grid_rows, grid_cols, start_idx=3):
    """Flattens the image to (grid_cols*CELL, grid_rows*CELL) with Start at Bottom-Left."""
    warp_w = grid_cols * CELL_PIXELS
    warp_h = grid_rows * CELL_PIXELS

    s = pts.sum(axis=1)
    tl = pts[np.argmin(s)]
    br = pts[np.argmax(s)]
    diff = np.diff(pts, axis=1)
    tr = pts[np.argmin(diff)]
    bl = pts[np.argmax(diff)]

    ordered_rect = np.array([tl, tr, br, bl], dtype="float32")
    grid_targets = np.array(
        [
            [0, warp_h - 1],           # Bottom-Left (START)
            [0, 0],                    # Top-Left
            [warp_w - 1, 0],           # Top-Right
            [warp_w - 1, warp_h - 1],  # Bottom-Right
        ],
        dtype="float32",
    )

    dst = np.zeros((4, 2), dtype="float32")
    for i in range(4):
        dst[(start_idx + i) % 4] = grid_targets[i]

    matrix = cv2.getPerspectiveTransform(ordered_rect, dst)
    high_contrast_img = get_contrast_channel(image)
    return cv2.warpPerspective(high_contrast_img, matrix, (warp_w, warp_h))


def detect_walls(warped_img, grid_rows, grid_cols, sensitivity, manual_h, manual_v):
    """Detects walls using Adaptive Thresholding + Line-Projection peak detection."""
    warp_h, warp_w = warped_img.shape[:2]
    blurred = cv2.GaussianBlur(warped_img, (3, 3), 0)

    c_offset = int(round(-24 + (sensitivity / 100.0) * 20))
    min_coverage = 0.75 - (sensitivity / 100.0) * 0.30

    thresh = cv2.adaptiveThreshold(
        blurred, 255, cv2.ADAPTIVE_THRESH_GAUSSIAN_C, cv2.THRESH_BINARY, 41, c_offset
    )

    h_walls = np.zeros((grid_rows + 1, grid_cols), dtype=bool)
    v_walls = np.zeros((grid_rows, grid_cols + 1), dtype=bool)

    tolerance = 4
    margin = 8

    for row in range(1, grid_rows):
        y_pos = row * CELL_PIXELS
        y_min = max(0, y_pos - tolerance)
        y_max = min(warp_h, y_pos + tolerance)
        for col in range(grid_cols):
            x_start = col * CELL_PIXELS
            strip = thresh[y_min:y_max, x_start + margin : x_start + CELL_PIXELS - margin]
            if strip.size > 0 and np.mean(np.max(strip, axis=0) > 0) >= min_coverage:
                h_walls[row][col] = True

    for col in range(1, grid_cols):
        x_pos = col * CELL_PIXELS
        x_min = max(0, x_pos - tolerance)
        x_max = min(warp_w, x_pos + tolerance)
        for row in range(grid_rows):
            y_start = row * CELL_PIXELS
            strip = thresh[y_start + margin : y_start + CELL_PIXELS - margin, x_min:x_max]
            if strip.size > 0 and np.mean(np.max(strip, axis=1) > 0) >= min_coverage:
                v_walls[row][col] = True

    # Enforce outer perimeter walls & Start cell East wall
    for col in range(grid_cols):
        h_walls[0][col] = True
        h_walls[grid_rows][col] = True
    for row in range(grid_rows):
        v_walls[row][0] = True
        v_walls[row][grid_cols] = True
    if grid_rows >= 1 and grid_cols >= 2:
        v_walls[grid_rows - 1][1] = True

    # Apply manual overrides
    for (r, c), val in manual_h.items():
        if 1 <= r < grid_rows and 0 <= c < grid_cols:
            h_walls[r][c] = val
    for (r, c), val in manual_v.items():
        if 0 <= r < grid_rows and 1 <= c < grid_cols:
            v_walls[r][c] = val

    return h_walls, v_walls


def find_isolated_posts(h_walls, v_walls, grid_rows, grid_cols, goal_cells):
    """Finds interior posts with 0 touching walls (excluding posts inside goal blocks)."""
    isolated = []
    for r in range(1, grid_rows):
        for c in range(1, grid_cols):
            if {(r - 1, c - 1), (r - 1, c), (r, c - 1), (r, c)}.issubset(goal_cells):
                continue
            if not (
                h_walls[r][c - 1]
                or h_walls[r][c]
                or v_walls[r - 1][c]
                or v_walls[r][c]
            ):
                isolated.append((r, c))
    return isolated


def generate_text_maze(h_walls, v_walls, grid_rows, grid_cols, goal_cells):
    """Converts wall data into standard ASCII using 'o' for posts with S and G."""
    maze_str = ""
    start_cell = (grid_rows - 1, 0)

    for row in range(grid_rows):
        for col in range(grid_cols):
            maze_str += "o---" if h_walls[row][col] else "o   "
        maze_str += "o\n"

        for col in range(grid_cols):
            wall_char = "|" if v_walls[row][col] else " "
            if (row, col) == start_cell:
                cell_content = " S "
            elif (row, col) in goal_cells:
                cell_content = " G "
            else:
                cell_content = "   "
            maze_str += wall_char + cell_content

        maze_str += "|\n" if v_walls[row][grid_cols] else " \n"

    for col in range(grid_cols):
        maze_str += "o---" if h_walls[grid_rows][col] else "o   "
    maze_str += "o\n"
    return maze_str


class MazeScannerApp:
    def __init__(self, win, image_path, output_path, debug_image_path):
        self.win = win
        self.output_path = output_path
        self.debug_image_path = debug_image_path
        self.result = None
        self._ready = False

        self.grid_rows = 16
        self.grid_cols = 16
        self.goal_cells = default_goal_cells(self.grid_rows, self.grid_cols)

        self.original_image = None
        self.undistorted_image = None
        self.warped_image = None
        self.points = None
        self.dragging_idx = -1
        self.start_corner_idx = 3  # Default: Bottom-Left
        self.manual_h = {}
        self.manual_v = {}
        self.h_walls = None
        self.v_walls = None

        # Photo Zoom & Pan state
        self.zoom = 1.0
        self.view_cx = 0.0
        self.view_cy = 0.0
        self.panning = False
        self.pan_start_px = (0, 0)
        self.pan_start_view = (0.0, 0.0)
        self.p_scale = 1.0

        # Preview scaling state
        self._preview_buf = None
        self._photo_tk = None
        self._preview_tk = None
        self.g_scale, self.g_dx, self.g_dy = 1.0, 0, 0

        self.win.title("Maze Scanner")
        self.win.protocol("WM_DELETE_WINDOW", self.on_cancel)
        self.win.withdraw()

        if not image_path:
            image_path = self._ask_photo()
            if not image_path:
                self.win.destroy()
                return

        if not self._load_image(image_path):
            self.win.destroy()
            return

        self._build_ui()
        self.win.deiconify()
        self._ready = True
        self.recompute()

    def _ask_photo(self):
        self.win.attributes("-topmost", True)
        path = filedialog.askopenfilename(
            parent=self.win,
            filetypes=[
                ("Image Files", "*.jpg *.jpeg *.png *.bmp *.webp *.tif *.tiff"),
                ("All Files", "*.*"),
            ],
        )
        self.win.attributes("-topmost", False)
        return path

    def _load_image(self, path):
        img = load_image_safe(path)
        if img is None:
            print(f"Error: Could not load image '{path}'.")
            return False

        h, w = img.shape[:2]
        if max(h, w) > 1000:
            scale = 1000 / max(h, w)
            self.original_image = cv2.resize(img, (int(w * scale), int(h * scale)))
        else:
            self.original_image = img.copy()

        self.manual_h.clear()
        self.manual_v.clear()
        self.start_corner_idx = 3

        ih, iw = self.original_image.shape[:2]
        self.zoom = 1.0
        self.view_cx = iw / 2.0
        self.view_cy = ih / 2.0

        temp = apply_lens_undistort(self.original_image, 285)
        self.points = get_centered_maze_corners(temp)
        return True

    def _build_ui(self):
        self.win.geometry("1280x760")
        self.win.minsize(860, 520)

        # --- ROW 1: ACTION BUTTONS ---
        bar1 = ttk.Frame(self.win, padding=(8, 6, 8, 2))
        bar1.pack(side=tk.TOP, fill=tk.X)

        ttk.Button(bar1, text="Open Photo", command=self.on_open_photo).pack(side=tk.LEFT, padx=3)
        ttk.Button(bar1, text="Reset Zoom", command=self.on_reset_zoom).pack(side=tk.LEFT, padx=3)
        ttk.Button(bar1, text="Snap to Pegs", command=self.on_snap).pack(side=tk.LEFT, padx=3)
        ttk.Button(bar1, text="Rotate Start", command=self.on_rotate).pack(side=tk.LEFT, padx=3)

        self.goal_mode_var = tk.BooleanVar(value=False)
        tk.Checkbutton(
            bar1,
            text="Set Goal",
            variable=self.goal_mode_var,
            indicatoron=False,
            selectcolor="#0d6efd",
            fg="black",
            padx=10,
            pady=3,
            relief=tk.RAISED,
        ).pack(side=tk.LEFT, padx=3)

        ttk.Button(bar1, text="Reset Goal", command=self.on_reset_goal).pack(side=tk.LEFT, padx=3)
        ttk.Button(bar1, text="Clear Edits", command=self.on_clear_edits).pack(side=tk.LEFT, padx=3)

        tk.Button(
            bar1,
            text="Done",
            command=self.on_done,
            bg="#198754",
            fg="white",
            activebackground="#157347",
            activeforeground="white",
            width=10,
            relief=tk.RAISED,
        ).pack(side=tk.RIGHT, padx=4)

        ttk.Button(bar1, text="Cancel", command=self.on_cancel, width=10).pack(
            side=tk.RIGHT, padx=4
        )

        # --- ROW 2: SIZE & TUNING CONTROLS ---
        bar2 = ttk.Frame(self.win, padding=(8, 2, 8, 6))
        bar2.pack(side=tk.TOP, fill=tk.X)

        ttk.Label(bar2, text="Cols").pack(side=tk.LEFT, padx=(3, 3))
        self.cols_var = tk.IntVar(value=16)
        cols_spin = ttk.Spinbox(
            bar2,
            from_=4,
            to=MAX_MAZE_DIM,
            width=4,
            textvariable=self.cols_var,
            command=self.on_size_change,
        )
        cols_spin.pack(side=tk.LEFT, padx=(0, 8))
        cols_spin.bind("<Return>", lambda _e: self.on_size_change())
        cols_spin.bind("<FocusOut>", lambda _e: self.on_size_change())

        ttk.Label(bar2, text="Rows").pack(side=tk.LEFT, padx=(0, 3))
        self.rows_var = tk.IntVar(value=16)
        rows_spin = ttk.Spinbox(
            bar2,
            from_=4,
            to=MAX_MAZE_DIM,
            width=4,
            textvariable=self.rows_var,
            command=self.on_size_change,
        )
        rows_spin.pack(side=tk.LEFT, padx=(0, 10))
        rows_spin.bind("<Return>", lambda _e: self.on_size_change())
        rows_spin.bind("<FocusOut>", lambda _e: self.on_size_change())

        ttk.Separator(bar2, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=8)

        ttk.Label(bar2, text="Lens Fix").pack(side=tk.LEFT, padx=(0, 4))
        self.lens_var = tk.IntVar(value=285)
        tk.Scale(
            bar2,
            from_=0,
            to=1000,
            orient=tk.HORIZONTAL,
            variable=self.lens_var,
            showvalue=False,
            length=160,
            command=lambda _v: self.recompute(),
        ).pack(side=tk.LEFT, padx=(0, 12))

        ttk.Label(bar2, text="Sensitivity").pack(side=tk.LEFT, padx=(0, 4))
        self.sens_var = tk.IntVar(value=55)
        tk.Scale(
            bar2,
            from_=0,
            to=100,
            orient=tk.HORIZONTAL,
            variable=self.sens_var,
            showvalue=False,
            length=140,
            command=lambda _v: self.recompute(),
        ).pack(side=tk.LEFT, padx=(0, 8))

        # --- MAIN TWO-PANE WORKSPACE ---
        workspace = ttk.Frame(self.win, padding=(6, 0, 6, 6))
        workspace.pack(side=tk.TOP, fill=tk.BOTH, expand=True)
        workspace.columnconfigure(0, weight=3)
        workspace.columnconfigure(1, weight=2)
        workspace.rowconfigure(0, weight=1)

        self.photo_canvas = tk.Canvas(workspace, bg="#1e1e1e", highlightthickness=0)
        self.photo_canvas.grid(row=0, column=0, sticky="nsew", padx=(0, 4))

        self.preview_canvas = tk.Canvas(workspace, bg="#1e1e1e", highlightthickness=0)
        self.preview_canvas.grid(row=0, column=1, sticky="nsew", padx=(4, 0))

        # Photo Canvas Mouse, Wheel & Resize Events
        self.photo_canvas.bind("<ButtonPress-1>", self._on_photo_down)
        self.photo_canvas.bind("<B1-Motion>", self._on_photo_drag)
        self.photo_canvas.bind("<ButtonRelease-1>", self._on_photo_up)
        self.photo_canvas.bind("<ButtonPress-3>", self._on_pan_down)
        self.photo_canvas.bind("<B3-Motion>", self._on_pan_drag)
        self.photo_canvas.bind("<ButtonRelease-3>", self._on_photo_up)
        self.photo_canvas.bind("<MouseWheel>", self._on_photo_wheel)
        self.photo_canvas.bind("<Button-4>", self._on_photo_wheel)
        self.photo_canvas.bind("<Button-5>", self._on_photo_wheel)
        self.photo_canvas.bind("<Configure>", lambda _e: self.render_photo_canvas())

        # Preview Canvas Click & Resize Events
        self.preview_canvas.bind("<ButtonPress-1>", self._on_preview_click)
        self.preview_canvas.bind("<Configure>", lambda _e: self.render_preview_canvas())

    def on_open_photo(self):
        path = self._ask_photo()
        if path and self._load_image(path):
            self.lens_var.set(285)
            self.recompute()

    def on_reset_zoom(self):
        if self.original_image is None:
            return
        ih, iw = self.original_image.shape[:2]
        self.zoom = 1.0
        self.view_cx = iw / 2.0
        self.view_cy = ih / 2.0
        self.render_photo_canvas()

    def on_size_change(self):
        if not self._ready:
            return
        try:
            c = int(self.cols_var.get())
            r = int(self.rows_var.get())
        except (ValueError, tk.TclError):
            return

        c = max(4, min(MAX_MAZE_DIM, c))
        r = max(4, min(MAX_MAZE_DIM, r))
        self.cols_var.set(c)
        self.rows_var.set(r)

        if c != self.grid_cols or r != self.grid_rows:
            self.grid_cols = c
            self.grid_rows = r
            self.goal_cells = default_goal_cells(self.grid_rows, self.grid_cols)
            self.manual_h.clear()
            self.manual_v.clear()
            self.recompute()

    def on_reset_goal(self):
        self.goal_cells = default_goal_cells(self.grid_rows, self.grid_cols)
        self.recompute()

    def on_snap(self):
        if self.undistorted_image is None:
            return
        gray = get_contrast_channel(self.undistorted_image)
        h, w = gray.shape[:2]
        cx_m = np.mean(self.points[:, 0])
        cy_m = np.mean(self.points[:, 1])

        search_radius = 14
        snapped = []
        for pt in self.points:
            px, py = int(pt[0]), int(pt[1])
            dx, dy = px - cx_m, py - cy_m
            norm = math.hypot(dx, dy)
            dir_x = (dx / norm) if norm > 0 else 0
            dir_y = (dy / norm) if norm > 0 else 0

            x1, y1 = max(0, px - search_radius), max(0, py - search_radius)
            x2, y2 = min(w, px + search_radius), min(h, py + search_radius)
            roi = gray[y1:y2, x1:x2]
            if roi.size == 0:
                snapped.append(pt)
                continue

            blurred = cv2.GaussianBlur(roi, (3, 3), 0)
            corners = cv2.goodFeaturesToTrack(
                blurred, maxCorners=8, qualityLevel=0.03, minDistance=2, blockSize=3
            )
            if corners is not None and len(corners) > 0:
                best_c, min_cost = None, float("inf")
                for c in corners:
                    gx, gy = x1 + c[0][0], y1 + c[0][1]
                    dist = math.hypot(gx - px, gy - py)
                    out_proj = (gx - px) * dir_x + (gy - py) * dir_y
                    cost = dist - (0.4 * out_proj)
                    if cost < min_cost:
                        min_cost = cost
                        best_c = (gx, gy)
                snapped.append([best_c[0], best_c[1]] if best_c else pt)
            else:
                snapped.append(pt)

        self.points = np.array(snapped, dtype="float32")
        self.recompute()

    def on_rotate(self):
        self.start_corner_idx = (self.start_corner_idx + 1) % 4
        self.recompute()

    def on_clear_edits(self):
        self.manual_h.clear()
        self.manual_v.clear()
        self.recompute()

    def on_done(self):
        if self.warped_image is not None and self.h_walls is not None:
            if self.debug_image_path:
                cv2.imwrite(self.debug_image_path, self.warped_image)
            maze_text = generate_text_maze(
                self.h_walls, self.v_walls, self.grid_rows, self.grid_cols, self.goal_cells
            )
            if self.output_path:
                with open(self.output_path, "w") as f:
                    f.write(maze_text)
            self.result = maze_text
        self.win.destroy()

    def on_cancel(self):
        self.result = None
        self.win.destroy()

    def recompute(self):
        if not self._ready or self.original_image is None:
            return

        k1_val = self.lens_var.get()
        sens_val = self.sens_var.get()
        self.undistorted_image = apply_lens_undistort(self.original_image, k1_val)

        # Render Photo Canvas (vectors stay crisp at any zoom)
        self.render_photo_canvas()

        # --- Prepare Grid Preview Buffer (Zero text overlays) ---
        self.warped_image = get_birdseye_view_from_points(
            self.undistorted_image, self.points, self.grid_rows, self.grid_cols, self.start_corner_idx
        )
        warp_h, warp_w = self.warped_image.shape[:2]
        prev_disp = cv2.cvtColor(self.warped_image, cv2.COLOR_GRAY2BGR)

        for r in range(self.grid_rows + 1):
            y = r * CELL_PIXELS
            cv2.line(prev_disp, (0, y), (warp_w, y), (255, 220, 0), 1)
        for c in range(self.grid_cols + 1):
            x = c * CELL_PIXELS
            cv2.line(prev_disp, (x, 0), (x, warp_h), (255, 220, 0), 1)

        for r in range(self.grid_rows + 1):
            for c in range(self.grid_cols + 1):
                cv2.circle(prev_disp, (c * CELL_PIXELS, r * CELL_PIXELS), 2, (255, 255, 255), -1)

        # Visual-only Goal boxes (Green)
        for gr, gc in self.goal_cells:
            if 0 <= gr < self.grid_rows and 0 <= gc < self.grid_cols:
                cv2.rectangle(
                    prev_disp,
                    (gc * CELL_PIXELS + 6, gr * CELL_PIXELS + 6),
                    ((gc + 1) * CELL_PIXELS - 6, (gr + 1) * CELL_PIXELS - 6),
                    (0, 255, 0),
                    2,
                )

        # Visual-only Start box (Yellow) at Bottom-Left
        sr = self.grid_rows - 1
        cv2.rectangle(
            prev_disp,
            (6, sr * CELL_PIXELS + 6),
            (CELL_PIXELS - 6, (sr + 1) * CELL_PIXELS - 6),
            (0, 255, 255),
            2,
        )

        self.h_walls, self.v_walls = detect_walls(
            self.warped_image, self.grid_rows, self.grid_cols, sens_val, self.manual_h, self.manual_v
        )

        for r in range(self.grid_rows + 1):
            for c in range(self.grid_cols):
                if self.h_walls[r][c]:
                    color = (0, 140, 255) if (r, c) in self.manual_h else (0, 0, 255)
                    cv2.line(
                        prev_disp,
                        (c * CELL_PIXELS, r * CELL_PIXELS),
                        ((c + 1) * CELL_PIXELS, r * CELL_PIXELS),
                        color,
                        3,
                    )

        for r in range(self.grid_rows):
            for c in range(self.grid_cols + 1):
                if self.v_walls[r][c]:
                    color = (0, 140, 255) if (r, c) in self.manual_v else (0, 0, 255)
                    cv2.line(
                        prev_disp,
                        (c * CELL_PIXELS, r * CELL_PIXELS),
                        (c * CELL_PIXELS, (r + 1) * CELL_PIXELS),
                        color,
                        3,
                    )

        for pr, pc in find_isolated_posts(
            self.h_walls, self.v_walls, self.grid_rows, self.grid_cols, self.goal_cells
        ):
            cv2.circle(prev_disp, (pc * CELL_PIXELS, pr * CELL_PIXELS), 8, (0, 220, 255), 2)

        self._preview_buf = prev_disp
        self.render_preview_canvas()

    def _bgr_to_tk(self, bgr_img):
        h, w = bgr_img.shape[:2]
        rgb = cv2.cvtColor(bgr_img, cv2.COLOR_BGR2RGB)
        header = f"P6\n{w} {h}\n255\n".encode("ascii")
        return tk.PhotoImage(master=self.win, width=w, height=h, data=header + rgb.tobytes(), format="PPM")

    def render_photo_canvas(self):
        if self.undistorted_image is None:
            return
        cw = self.photo_canvas.winfo_width()
        ch = self.photo_canvas.winfo_height()
        if cw < 10 or ch < 10:
            return

        ih, iw = self.undistorted_image.shape[:2]
        base_scale = min(cw / iw, ch / ih)
        self.p_scale = base_scale * self.zoom

        if self.zoom <= 1.0:
            self.view_cx = iw / 2.0
            self.view_cy = ih / 2.0

        # Crop only the visible image region for smooth, lag-free high zoom
        x0_f = self.view_cx - (cw / 2.0) / self.p_scale
        y0_f = self.view_cy - (ch / 2.0) / self.p_scale
        x1_f = self.view_cx + (cw / 2.0) / self.p_scale
        y1_f = self.view_cy + (ch / 2.0) / self.p_scale

        ix0 = max(0, int(math.floor(x0_f)))
        iy0 = max(0, int(math.floor(y0_f)))
        ix1 = min(iw, int(math.ceil(x1_f)))
        iy1 = min(ih, int(math.ceil(y1_f)))

        self.photo_canvas.delete("all")

        if ix1 > ix0 and iy1 > iy0:
            sx0 = int(round(cw / 2.0 + (ix0 - self.view_cx) * self.p_scale))
            sy0 = int(round(ch / 2.0 + (iy0 - self.view_cy) * self.p_scale))
            sx1 = int(round(cw / 2.0 + (ix1 - self.view_cx) * self.p_scale))
            sy1 = int(round(ch / 2.0 + (iy1 - self.view_cy) * self.p_scale))
            tw, th = max(1, sx1 - sx0), max(1, sy1 - sy0)

            crop = self.undistorted_image[iy0:iy1, ix0:ix1]
            interp = cv2.INTER_NEAREST if self.p_scale > 3.0 else cv2.INTER_LINEAR
            resized = cv2.resize(crop, (tw, th), interpolation=interp)
            self._photo_tk = self._bgr_to_tk(resized)
            self.photo_canvas.create_image(sx0, sy0, anchor=tk.NW, image=self._photo_tk)

        # Draw crisp vector boundary & corner handles directly on the canvas
        screen_pts = []
        for pt in self.points:
            sx = cw / 2.0 + (pt[0] - self.view_cx) * self.p_scale
            sy = ch / 2.0 + (pt[1] - self.view_cy) * self.p_scale
            screen_pts.append((sx, sy))

        for i in range(4):
            p1 = screen_pts[i]
            p2 = screen_pts[(i + 1) % 4]
            self.photo_canvas.create_line(p1[0], p1[1], p2[0], p2[1], fill="#00ff00", width=2)

        for sx, sy in screen_pts:
            self.photo_canvas.create_oval(sx - 11, sy - 11, sx + 11, sy + 11, outline="#00ff00", width=1)
            self.photo_canvas.create_oval(sx - 3, sy - 3, sx + 3, sy + 3, fill="#ff0000", outline="")

        # Cyan square marker on active Start Corner (no text)
        s = self.points.sum(axis=1)
        tl = self.points[np.argmin(s)]
        br = self.points[np.argmax(s)]
        diff = np.diff(self.points, axis=1)
        tr = self.points[np.argmin(diff)]
        bl = self.points[np.argmax(diff)]
        ordered = [tl, tr, br, bl]
        st = ordered[self.start_corner_idx]
        ssx = cw / 2.0 + (st[0] - self.view_cx) * self.p_scale
        ssy = ch / 2.0 + (st[1] - self.view_cy) * self.p_scale
        self.photo_canvas.create_rectangle(
            ssx - 16, ssy - 16, ssx + 16, ssy + 16, outline="#00ffff", width=2
        )

    def render_preview_canvas(self):
        if self._preview_buf is None:
            return
        cw = self.preview_canvas.winfo_width()
        ch = self.preview_canvas.winfo_height()
        if cw < 10 or ch < 10:
            return

        warp_h, warp_w = self._preview_buf.shape[:2]
        self.g_scale = min(cw / warp_w, ch / warp_h)
        nw = max(1, int(warp_w * self.g_scale))
        nh = max(1, int(warp_h * self.g_scale))
        self.g_dx = (cw - nw) // 2
        self.g_dy = (ch - nh) // 2

        resized = cv2.resize(self._preview_buf, (nw, nh))
        self._preview_tk = self._bgr_to_tk(resized)
        self.preview_canvas.delete("all")
        self.preview_canvas.create_image(self.g_dx, self.g_dy, anchor=tk.NW, image=self._preview_tk)

    def _canvas_to_img(self, cx_px, cy_px):
        cw = self.photo_canvas.winfo_width()
        ch = self.photo_canvas.winfo_height()
        ix = self.view_cx + (cx_px - cw / 2.0) / self.p_scale
        iy = self.view_cy + (cy_px - ch / 2.0) / self.p_scale
        return ix, iy

    def _on_photo_wheel(self, event):
        if self.undistorted_image is None:
            return
        cw = self.photo_canvas.winfo_width()
        ch = self.photo_canvas.winfo_height()
        ih, iw = self.undistorted_image.shape[:2]
        base_scale = min(cw / iw, ch / ih)

        # Cross-platform mouse wheel direction
        if event.num == 4 or (hasattr(event, "delta") and event.delta > 0):
            factor = 1.25
        elif event.num == 5 or (hasattr(event, "delta") and event.delta < 0):
            factor = 0.8
        else:
            return

        old_scale = base_scale * self.zoom
        ix = self.view_cx + (event.x - cw / 2.0) / old_scale
        iy = self.view_cy + (event.y - ch / 2.0) / old_scale

        self.zoom = float(np.clip(self.zoom * factor, 1.0, 10.0))
        if self.zoom <= 1.02:
            self.zoom = 1.0
            self.view_cx = iw / 2.0
            self.view_cy = ih / 2.0
        else:
            new_scale = base_scale * self.zoom
            self.view_cx = float(np.clip(ix - (event.x - cw / 2.0) / new_scale, 0, iw))
            self.view_cy = float(np.clip(iy - (event.y - ch / 2.0) / new_scale, 0, ih))

        self.render_photo_canvas()

    def _on_photo_down(self, event):
        if self.undistorted_image is None:
            return
        cw = self.photo_canvas.winfo_width()
        ch = self.photo_canvas.winfo_height()

        # Hit-test in screen pixels (stays consistent at any zoom level!)
        self.dragging_idx = -1
        for i, pt in enumerate(self.points):
            sx = cw / 2.0 + (pt[0] - self.view_cx) * self.p_scale
            sy = ch / 2.0 + (pt[1] - self.view_cy) * self.p_scale
            if math.hypot(event.x - sx, event.y - sy) < 22:
                self.dragging_idx = i
                return

        # Left-drag on empty space pans when zoomed in
        if self.zoom > 1.0:
            self.panning = True
            self.pan_start_px = (event.x, event.y)
            self.pan_start_view = (self.view_cx, self.view_cy)

    def _on_photo_drag(self, event):
        if self.undistorted_image is None:
            return
        ih, iw = self.undistorted_image.shape[:2]

        if self.dragging_idx != -1:
            rx, ry = self._canvas_to_img(event.x, event.y)
            self.points[self.dragging_idx] = [
                np.clip(rx, 0, iw - 1),
                np.clip(ry, 0, ih - 1),
            ]
            self.recompute()
        elif self.panning:
            dx = (event.x - self.pan_start_px[0]) / self.p_scale
            dy = (event.y - self.pan_start_px[1]) / self.p_scale
            self.view_cx = float(np.clip(self.pan_start_view[0] - dx, 0, iw))
            self.view_cy = float(np.clip(self.pan_start_view[1] - dy, 0, ih))
            self.render_photo_canvas()

    def _on_pan_down(self, event):
        if self.undistorted_image is None:
            return
        self.panning = True
        self.pan_start_px = (event.x, event.y)
        self.pan_start_view = (self.view_cx, self.view_cy)

    def _on_pan_drag(self, event):
        if not self.panning or self.undistorted_image is None:
            return
        ih, iw = self.undistorted_image.shape[:2]
        dx = (event.x - self.pan_start_px[0]) / self.p_scale
        dy = (event.y - self.pan_start_px[1]) / self.p_scale
        self.view_cx = float(np.clip(self.pan_start_view[0] - dx, 0, iw))
        self.view_cy = float(np.clip(self.pan_start_view[1] - dy, 0, ih))
        self.render_photo_canvas()

    def _on_photo_up(self, _event):
        self.dragging_idx = -1
        self.panning = False

    def _on_preview_click(self, event):
        if self.h_walls is None or self.warped_image is None:
            return
        warp_h, warp_w = self.warped_image.shape[:2]
        gx = (event.x - self.g_dx) / self.g_scale
        gy = (event.y - self.g_dy) / self.g_scale
        if gx < 0 or gx >= warp_w or gy < 0 or gy >= warp_h:
            return

        fx = gx / float(CELL_PIXELS)
        fy = gy / float(CELL_PIXELS)

        # Goal Selection Mode: toggle clicked cell as a Goal cell
        if self.goal_mode_var.get():
            col = int(np.clip(math.floor(fx), 0, self.grid_cols - 1))
            row = int(np.clip(math.floor(fy), 0, self.grid_rows - 1))
            if (row, col) == (self.grid_rows - 1, 0):
                return  # Keep Start cell reserved
            if (row, col) in self.goal_cells:
                self.goal_cells.remove((row, col))
            else:
                self.goal_cells.add((row, col))
            self.recompute()
            return

        # Normal Mode: toggle nearest interior wall edge
        hr = int(round(fy))
        hc = int(np.clip(math.floor(fx), 0, self.grid_cols - 1))
        dist_h = abs(fy - hr) * CELL_PIXELS

        vc = int(round(fx))
        vr = int(np.clip(math.floor(fy), 0, self.grid_rows - 1))
        dist_v = abs(fx - vc) * CELL_PIXELS

        if min(dist_h, dist_v) > 14:
            return

        if dist_h < dist_v:
            if 1 <= hr < self.grid_rows:
                self.manual_h[(hr, hc)] = not self.h_walls[hr][hc]
                self.recompute()
        else:
            if 1 <= vc < self.grid_cols:
                self.manual_v[(vr, vc)] = not self.v_walls[vr][vc]
                self.recompute()


def scan_maze(image_path=None, output_path="maze_output.txt", debug_image_path="debug_warp.jpg"):
    """
    Launches the native Windows maze scanner GUI.
    Saves the text maze to output_path and returns the string (or None if cancelled).
    """
    is_subwindow = tk._default_root is not None
    win = tk.Toplevel(tk._default_root) if is_subwindow else tk.Tk()

    app = MazeScannerApp(win, image_path, output_path, debug_image_path)
    if win.winfo_exists():
        if is_subwindow:
            win.wait_window()
        else:
            win.mainloop()

    return app.result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Micromouse Maze Scanner")
    parser.add_argument("image", nargs="?", default=None, help="Input maze image path")
    parser.add_argument("output", nargs="?", default="maze_output.txt", help="Output text maze file path")
    args = parser.parse_args()

    result = scan_maze(image_path=args.image, output_path=args.output)
    if result is None:
        sys.exit(1)

    print(result)