# #h-f86355c7a5dcec61 静态时间标尺与弱场频率余项


习题 #h-f122ac1a24c90560（练习 12.1）：在静态图中取 $t'=\kappa t$、$\kappa>0$，求新 lapse、守恒量，核对两钟实测固有时和频率比。

解答 #h-42cffd805aa4a885（对应 @h-f122ac1a24c90560）：时间坐标的实际切映射把时间分量乘以 $\kappa$，故新图中的同一度量有 $N'=N/\kappa$，而 $\mathcal E'=\mathcal E/\kappa$。两处固定空间位置的读数分别满足 $N'dt'=Ndt$ 和 $\mathcal E'/N'=\mathcal E/N$，各自频率及其比均保持。$\log N'$ 和 $\log N$ 的空间微分相同，因此固定位置者的加速度向量也保持。

习题 #h-0566d1aaf90d0b80（练习 12.5）：设 $N=1+\Phi/c^2$。在两个端点 $|\Phi|/c^2\le\varepsilon<1$ 的假设下，给出静态频率比的线性近似的精确余项和绝对界，并计算固定位置的加速度向量。

解答 #h-32aaa66d1f87033a（对应 @h-0566d1aaf90d0b80）：令 $p_i=\Phi(x_i)/c^2$。定理 @h-272bba6c52f5bb44 的实际频率比是 $(1+p_\mathrm e)/(1+p_\mathrm r)$，即 $1+(p_\mathrm e-p_\mathrm r)+\mathcal R$，其中 $\mathcal R=-p_\mathrm r(p_\mathrm e-p_\mathrm r)/(1+p_\mathrm r)$，并有 $|\mathcal R|\le 2\varepsilon^2/(1-\varepsilon)$。从真实静态度量的时间系数算出 Christoffel 分量，再用固定位置的固有时归一化给出 $c^2\nabla_h\log N$；这在给定 lapse 下化为 $\nabla_h\Phi/(1+\Phi/c^2)$。
