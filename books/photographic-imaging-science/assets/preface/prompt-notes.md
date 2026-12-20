# 序章配图

两幅图使用内置 ImageGen 生成。场景图展示马路两侧的相机和商店。对照图先用场景图作参考生成双幅照片，再编辑亮度和暗部噪点。

## 街角商店

[街角商店](street-corner.png)

```text
Use case: photorealistic-natural. Asset: one establishing photograph for the opening of a serious photography book.
A modern, everyday corner store on a city block at night, viewed from across a two-lane city street. A modest glass-front corner shop wraps around the corner of a real mixed-use brick-and-concrete block, warm neutral interior light, understated contemporary facade, a thin white fascia with no lettering, a small plain hours notice next to the door, and a dark, broad satin-gray side wall beside it. No old-fashioned Chinese lightbox, no visible words, no branding.
Show exactly how it is being photographed. Viewed slightly behind and to one side of a small digital camera on a black tripod on the near sidewalk. Camera and tripod stay at the near curb, well outside the road, small in the lower left foreground, pointing across both traffic lanes at the shop. The road with its markings occupies the middle and lower part of the frame; the opposite sidewalk and building corner are visible. An ordinary car is passing on the road, side-on, small enough not to hide the shop, with its rear lights visible. A short-exposure editorial photograph, car body legible, no prominent motion streak here. Keep the street arrangement and traffic physically plausible.
Landscape 3:2, natural street-level framing. Balanced modern night photography, crisp but not brittle, charcoal asphalt, quiet neutral architecture and warm shop spill, readable shadows. No excessive reflections, no neon, no cinematic color grading, no annotations, no watermarks.
```

## 曝光对照底图

```text
Use case: scientific-educational photo comparison. Input image 1 establishes the scene. Make one wide landscape diptych of two full photographs taken by the camera in the reference, from the near sidewalk looking across the road. Remove the foreground camera and tripod from the photographs. Copy the same recognizable composition to both panels: at the same scale and positions, the broad shadowed charcoal-gray wall on the left, warm glass-fronted unbranded corner shop on the right, white fascia, upper red brick, same two road lanes and opposite curb. Fixed camera. Exactly two equal panels side by side separated by a thin neutral gutter, no inset crops, no text.
LEFT — SHORT SHUTTER, SHADOWS LIFTED: one distinctly recognizable dark sedan driving left in the far lane, sharp individual car silhouette, wheels, and compact tail lamps; no light trail. The picture has plainly visible irregular high-ISO-style luminance grain plus some coarse dim red-green chroma speckle on the large charcoal wall and shaded asphalt. Make the grain and speckle clear even when each panel is viewed at 400 pixels across. Keep the visual effect credible for a strongly lifted underexposure.
RIGHT — LONG SHUTTER: the same lane shows long clean, mostly horizontal saturated red taillight streaks at rear-lamp height, trailing to the right from a car moving left. The streaks span a large fraction of the photograph and the moving car body is a faint smear, while the shop and fixed architecture stay clear. Dark wall and asphalt are much cleaner, with natural surface texture still visible. Keep the average brightness, warmth, exposure appearance and framing of the fixed areas close to the left.
Make the distinction immediate: discrete, sharp car vs sustained red light trail, and visibly noisy wall vs clean wall. Both panels are faithful photos of the same streetscape. Neither panel should have a tripod, text, borders, a watermark, graphical effects, or exaggerated neon. Combined image roughly 3:1.
```

## 加强明暗差异

```text
Use case: precise photographic exposure edit for a photography textbook. Edit Image 1, the existing two-panel night street comparison. Preserve its two equal side-by-side panels, divider, camera viewpoint, architecture, corner storefront, tree, two-lane roadway, and car positions. The previous pair is too similar in overall brightness. The main requirement of this revision is a striking, undeniable DARK LEFT and BRIGHT RIGHT exposure contrast, seen instantly even as a small thumbnail. Do not match the exposures or grade them to similar brightness.
LEFT / SHORT EXPOSURE: a genuinely underexposed nighttime photograph, about two to two and a half stops darker than the RIGHT across the fixed scene. Dim down the shop interior, white fascia, brick facade, sidewalk and road substantially; the fascia must read as dark charcoal-gray and the broad left wall must remain a deep shadow, not the medium gray of the original. The car is a distinct, reasonably sharp sedan, with small bright red tail lamps. Make obvious grain and irregular visible fine-to-coarse red/green chroma speckle on the near-black wall and dark road; some lighter noisy mottling in deep shadows remains visible even at 400-pixel panel width. Keep the car and architecture legible, rather than crushing the entire image to black.
RIGHT / LONG EXPOSURE: a visibly bright and clean nighttime photograph. The same white fascia should now read as warm ivory, bright golden store windows and the corner brick, sidewalk and road much better exposed. Dark wall and road are clean and detailed. Maintain nighttime color and a strong elongated red horizontal taillight trail with the car body motion-blurred. The building and tree stay sharp and the camera viewpoint and framing must match the left.
Brightness contrast is the first visual read, clearly stronger than the reference. Noise difference and car motion are the second reads. Apply the exposure difference globally; keep the same street lighting arrangement and color palette. Do not add signs, text, labels, frames, insets, unrelated objects, or graphic overlays. Use the same wide diptych aspect ratio.
```

## 校正机位后的对照

[最终对照图](street-exposures.png)

```text
Use case: precise photographic viewpoint correction. Output: one wide side-by-side pair of two photographs, equal landscape panels with a thin center divider. Image 1 is a wide behind-the-scenes photo establishing the real tripod location on the near sidewalk. Image 2 is the previous exposure pair; use it ONLY for the strength of the dark-versus-bright contrast, the noise, and the passing-car example. Its field of view is wrong and must be replaced.
Both new photos must be the actual field of view of the black tripod-mounted camera in Image 1. The viewpoint begins at the camera lens on the near curb, not at the wider observer position behind the camera. Aim forward, slightly to the right, across the road at the modern unbranded corner shop. Use a normal street photography view and flat, plausible perspective, approximately 40 mm full-frame equivalent. Tighter framing than the reference pair. Keep the store's brick upper story at the top, the bright glass doors and white fascia in the central-right view, and an area of the charcoal-gray exterior wall to its left. Keep the far sidewalk and far travel lane containing the passing car at the bottom, down to about the center of the roadway. The near-side tree and its canopy are to the left of and behind that camera and must be entirely outside BOTH frames. No tree, leaves, branches, near-side curb, near-side sidewalk, tripod, or photographer anywhere in EITHER panel; the foreground starts on the asphalt. Do not add replacement foliage. The left frame edge may fall partway across the opposite dark wall. Geometry, camera height, crop and scale strictly match on both sides.
LEFT: short exposure, visibly dark overall. The store interior is still faintly readable, the wall and asphalt are deep shadow with conspicuous coarse luminance and faint chroma noise, and a normal dark sedan driving left has a clear body and compact rear lamps. RIGHT: longer exposure, visibly much brighter than the left across façade, pavement and shop windows, with cleaner shadows. Fixed architecture stays sharp. The same path of the passing car is motion-blurred with a long horizontal red tail-light trail within the far lane. Preserve a night-time appearance and natural texture. Make the exposure contrast as strong as Image 2, while correcting the viewpoint and excluding all near-side objects. No labels, annotations, new branding, or watermarks.
```
