# #h-e6cc374304ba459a 两张平方高度图与推前密度

习题 #h-62468e56b1a6cb3e（同一个高度的两张图都要计入）：取 $0<a<b$，固定有正有限 $(d-1)$ 维 Lebesgue 测度的 Borel 集 $D\subseteq\mathbb R^{d-1}$。在 $D\times(-a,b)$ 上定义 $f(y,s)=s^2$，原测度的密度为 $1+\lambda s$，其中 $|\lambda|b<1$。分段写出该测度经 $f$ 的推前密度，说明在哪一段两张水平图的 $\lambda$ 项抵消，并用一维积分核对总质量。

解答 #h-117334cb638a5015（对应 @h-62468e56b1a6cb3e）：写 $A_D=\mathcal L^{d-1}(D)$。对 $t>0$，负分支 $s=-\sqrt t$ 在 $0<t<a^2$ 出现，正分支 $s=\sqrt t$ 在 $0<t<b^2$ 出现。每张图的 $\mathscr H^{d-1}$ 面积是 $A_D$，而两处的梯度长度均为 $2\sqrt t$。因此密度为
$$
\frac{A_D}{2\sqrt t}\left[
(1-\lambda\sqrt t)\mathbf1_{(0,a^2)}(t)
+(1+\lambda\sqrt t)\mathbf1_{(0,b^2)}(t)\right]\quad (t>0),
$$
其他地方为零，且 $t=0$ 没有点质量（$s=0$ 的 $d$ 维体积为零）。也就是说，$0<t<a^2$ 时密度是 $A_D/\sqrt t$，两张图的 $\lambda$ 项恰好抵消；$a^2<t<b^2$ 时只剩 $A_D(1+\lambda\sqrt t)/(2\sqrt t)$。总质量可逐分支计算：
$$
A_D\left(a-\frac{\lambda a^2}{2}+b+\frac{\lambda b^2}{2}\right)
=A_D\int_{-a}^b (1+\lambda s)\,ds,
$$
与原测度的质量正好相同。
