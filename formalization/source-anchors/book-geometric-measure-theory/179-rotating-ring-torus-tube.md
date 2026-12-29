# #h-135fbbc9a8c5aeed 用子午截面求标准环面的短管体积

习题 #h-c345258e708ec2fd（标准环面的真实短管）：不用 Gauss 曲率，直接用旋转环面的截面算薄管体积。提示：对 $\varepsilon<\min(r,R-r)$，截面是以 $(R,0)$ 为中心、半径 $r\pm\varepsilon$ 的环带，旋转体体积元的权是 $2\pi\rho$。

解答 #h-479cc7351d3210ed（对应 @h-c345258e708ec2fd）：在柱坐标的一个半平面截面，曲面由中心 $(R,0)$、半径 $r$ 的圆给出。因 $r+\varepsilon<R$，取到最近曲面点时可选相同方位角，距离变成截面内到该圆的平面距离。于是薄管截面为内外半径 $r-\varepsilon,r+\varepsilon$ 的环带。面积是 $4\pi r\varepsilon$，其相对 $\rho=R$ 的一阶矩由中心对称为零。积分 $2\pi\rho$ 即体积 $2\pi R\cdot4\pi r\varepsilon=8\pi^2Rr\varepsilon$。
