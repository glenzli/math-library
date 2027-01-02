# 第八十六章　让度量从内在曲率出发演化，体积与标量曲率怎样改变

Ricci 流是由流形自身的 Ricci 张量确定度量演化的内在几何流。第四十四至四十七章已介绍孤子及相关能量泛函。本章从一般度量变分公式出发，推导标量曲率与体积的演化方程，建立比较估计，并说明体积归一化所对应的空间尺度与时间重参数化。

## 86.1 从度量方程得到一个标量抛物方程

设 $M^n$ 是非空闭光滑流形，$n\ge2$，$g(t)$ 是在给定时间区间内满足
$$
 \partial_tg=-2\operatorname{Ric}_{g(t)}
 \tag{86.1}
$$
的光滑正定度量族。记 $R=\operatorname{tr}_g\operatorname{Ric}$，$\Delta=\operatorname{div}_g\nabla$，各个空间张量都取当前时刻的度量。这里只从给定光滑解推导先验关系，不把下面的标量式视为度量方程已经求解。

对于任意度量变分 $h=\partial_tg$，第四十六章的 (46.2)、(46.4) 给
$$
 \partial_t dV_g=\tfrac12\operatorname{tr}_g h\,dV_g,\qquad
 \partial_tR=-\langle h,\operatorname{Ric}\rangle
                        +\nabla^j\nabla^i h_{ij}-\Delta\operatorname{tr}h.
$$
令 $h=-2\operatorname{Ric}$，则 $\operatorname{tr}h=-2R$，而缩并 Bianchi 恒等式 $\nabla^i\operatorname{Ric}_{ij}=\nabla_jR/2$ 给 $\nabla^j\nabla^ih_{ij}=-\Delta R$。因此
$$
 \boxed{\partial_t R=\Delta R+2|\operatorname{Ric}|^2,\qquad
             \partial_t dV_g=-R\,dV_g.}
 \tag{86.2}
$$
标量曲率方程由扩散项及非负的二次反应项组成。体积元的变化由 Ricci 张量的迹决定：标量曲率为正时局部体积密度减小，为负时增大。

这里体积密度指固定流形的 Riemann 体积测度在同一局部坐标或固定正密度下的密度；其时间变化不要求给每个特征方向单独指定长度演化。

令 $V(t)=\int_MdV_g$、$r(t)=V(t)^{-1}\int_M R\,dV_g$，由 (86.2) 得
$$
 V'=-rV,\qquad
 \frac d{dt}\int_MR\,dV_g=\int_M(2|\operatorname{Ric}|^2-R^2)dV_g .
 \tag{86.3}
$$
第二个等式中，紧致无边界条件使 $\int\Delta R$ 为零，$-R^2$ 项源于体积元的变化。因此 (86.2) 的非负反应项不直接保证任意维数下总标量曲率或体积的单调性。

另由商法则可得未归一化平均标量曲率的精确变化率：
$$
 r'=2\langle|\operatorname{Ric}^{\circ}|^2\rangle_t+
 \left(\frac2n-1\right)\langle(R-r)^2\rangle_t+\frac2n r^2,
$$
其中 $\langle u\rangle_t=V(t)^{-1}\int_Mu\,dV_g$、$\operatorname{Ric}^{\circ}=\operatorname{Ric}-(R/n)g$。事实上 $r'=2\langle|\operatorname{Ric}|^2\rangle_t-\langle R^2\rangle_t+r^2$；拆分无迹部分即得上式。

## 86.2 尺度可变，但空间维数不变

将 Ricci 张量视为自伴变换，Cauchy–Schwarz 对其特征值给 $|\operatorname{Ric}|^2\ge R^2/n$，故
$$
 (\partial_t-\Delta)R\ge\frac2n R^2 .
 \tag{86.4}
$$
令 $R_0=\min_M R(0)$。考虑常微分方程 $y'=(2/n)y^2,\ y(0)=R_0$ 的显解
$$
 y(t)=\frac{R_0}{1-2R_0t/n}
 \tag{86.5}
$$
（当 $R_0=0$ 时理解为恒零）。在分母为正且流光滑的任意紧时间段，$w=R-y$ 满足
$$
 (\partial_t-\Delta)w\ge\frac2n(R+y)w.
$$
取 $C>\sup\frac2n(R+y)$，则 $e^{-Ct}w$ 不可能在正时间取得负的时空最小值：此处时间左导数非正、空间 Laplace 非负，但方程右侧的系数负乘负值严格正。因为初时 $w\ge0$，所以
$$
 \boxed{R(x,t)\ge y(t).}
 \tag{86.6}
$$
这个证明对 $R_0$ 正、负、零都成立，只要考虑的时间区间中 (86.5) 有有限值。特别地，$R_0>0$ 时右端在 $n/(2R_0)$ 处趋于正无穷；若流还光滑延伸至该时刻，紧性和光滑性会保证 $R$ 有界，矛盾。所以这给出光滑延拓时间上界，而不意味着奇异一定精确发生于该上界。

由初始下界 $R_0\ge0$ 得标量曲率始终非负。若 $R_0>0$，凡从该初值开始的光滑区间 $[0,T)$，都有 $T\le n/(2R_0)$；不要求解一直存在到该上界。

由 $V'/V=-r\le-y(t)$ 再积分，有
$$
 V(t)\le V(0)(1-2R_0t/n)^{n/2}.
 \tag{86.7}
$$
在初始下界为负时，该式给出体积至多按多项式速率增长的估计。这不意味着度量在各切向方向上均按相同倍率扩张。

## 86.3 精确模型：Einstein 因子可以各自改变尺度

若 $g_0$ 是 Einstein 度量，$\operatorname{Ric}_{g_0}=\lambda g_0$，则取 $c(t)=1-2\lambda t>0$ 和 $g(t)=c(t)g_0$。常数倍度量具有相同的 Levi-Civita 联络和同一个 $(0,2)$ Ricci 张量，故 $g_t=-2\lambda g_0=-2\operatorname{Ric}_{g(t)}$。它的标量曲率与体积为

这里 Einstein 常数 $\lambda$ 是在整个初始度量上固定的实常数。对于空间上一致的正倍率 $c(t)$，Christoffel 系数、混合曲率及协变 Ricci 张量不变，但其作为自伴线性算子的特征值乘 $c(t)^{-1}$，体积元乘 $c(t)^{n/2}$。
$$
 R(t)=\frac{n\lambda}{c(t)},\qquad V(t)=c(t)^{n/2}V(0).
$$
于是 (86.2)、(86.5)、(86.7) 上的所有相应等号均实现。正 $\lambda$ 缩小、负 $\lambda$ 扩张，零 $\lambda$ 静止。

更一般地，两个 Einstein 流形 $(M_i,g_i)$ 的维数为 $n_i$、Einstein 常数为 $\lambda_i$。取积度量
$$
 g(t)=c_1(t)g_1\oplus c_2(t)g_2,\qquad c_i(t)=1-2\lambda_i t>0 .
$$
因为积联络在各自切向分布独立，积 Ricci 为两个因子 Ricci 的直和，于是它也是 (86.1) 的解。在当前度量下，其 Ricci 算子的特征值为 $\lambda_i/c_i$，重数 $n_i$。故
$$
 R=\frac{n_1\lambda_1}{c_1}+\frac{n_2\lambda_2}{c_2},\qquad
 |\operatorname{Ric}|^2=\frac{n_1\lambda_1^2}{c_1^2}
                          +\frac{n_2\lambda_2^2}{c_2^2}.
$$
这些量均与空间位置无关，直接求导可验证 (86.2)。若两个 Einstein 常数异号，则两个因子分别收缩与扩张；仅由标量曲率不能恢复各因子的长度尺度变化。

## 86.4 固定总体积的归一化是如何得到的

对于一个给定的紧闭流 $g(t)$，令
$$
 c(t)=\left(\frac{V(0)}{V(t)}\right)^{2/n},\qquad
 s(t)=\int_0^tc(q)\,dq,\qquad \widehat g(s(t))=c(t)g(t).
$$
因为 $c>0$，$s$ 严格递增且光滑可逆到其值域；$\widehat g$ 的总体积恰为 $V(0)$。由 (86.3) 得 $c'/c=2r/n$，而其平均标量曲率 $\widehat r=r/c$。又 $\operatorname{Ric}_{\widehat g}=\operatorname{Ric}_{g(t)}$ 作为协变张量成立。对换时后的度量求导，
$$
 \boxed{
 \partial_s\widehat g=-2\operatorname{Ric}_{\widehat g}
                           +\frac2n\widehat r\,\widehat g .
 }
 \tag{86.8}
$$
式 (86.8) 为固定总体积的归一化 Ricci 流。对于其任意给定光滑解，体积元的变化率为 $(\widehat r-\widehat R)dV_{\widehat g}$，在全流形上的积分为零；但点态体积密度并不必保持不变。

该时间重参数化可逆地构造：若给定归一化流 $\widehat g(s)$，解 $a'(s)=-(2/n)\widehat r(s)a(s)$、$a(0)=1$，定义 $t(s)=\int_0^s a(q)dq$，则 $g(t(s))=a(s)\widehat g(s)$。因 $a>0$ 而 $t$ 严格递增，按链式法则 $\partial_tg=a^{-1}(a'\widehat g+a\partial_s\widehat g)=-2\operatorname{Ric}_{\widehat g}=-2\operatorname{Ric}_g$。在给定光滑时间值域内成立，不能单独推出任一时间参数下的全局存在。

将 (46.4) 再用于归一化方程，由 $\widehat r$ 空间常值可得
$$
 \partial_s\widehat R
      =\Delta_{\widehat g}\widehat R+2|\operatorname{Ric}_{\widehat g}|^2
                                   -\frac2n\widehat r\,\widehat R .
 \tag{86.9}
$$
若记 $\langle u\rangle=V(0)^{-1}\int u\,dV_{\widehat g}$，再用体积元变化，得到
$$
 \frac d{ds}\widehat r
 =2\langle|\operatorname{Ric}^{\circ}|^2\rangle
                +\left(\frac2n-1\right)\langle(\widehat R-\widehat r)^2\rangle ,
 \tag{86.10}
$$
其中 $\operatorname{Ric}^{\circ}=\operatorname{Ric}-(\widehat R/n)\widehat g$。这一式来自 $|\operatorname{Ric}|^2=|\operatorname{Ric}^{\circ}|^2+\widehat R^2/n$，以及 $\langle \widehat R\rangle=\widehat r$。当 $n=2$ 时，Ricci 恒为度量乘 $\widehat R/2$，两项都为零。曲面情况因而有进一步的共形结构，下一章将单独利用。

将 (86.9) 连同 $\partial_s dV=(\widehat r-\widehat R)dV$ 积分，得 $2\langle|\operatorname{Ric}|^2\rangle-\langle\widehat R^2\rangle+(1-2/n)\widehat r^2$；拆分无迹部分并使用方差恒等式后为 (86.10)。维数大于二时该式本身不保证平均标量曲率的单调方向。

## 习题

<div data-mb-exercise="ch86-ex01">

**练习 86.1。** 若初始标量曲率的最小值为 $-A<0$，写出 (86.6)、(86.7) 的具体表达式及当 $t\to\infty$ 时的渐近上、下界（只在解存在任意大时间的条件下）。为什么它们不能推出所有截面曲率也趋向零？

</div>

<div data-mb-exercise="ch86-ex02">

**练习 86.2。** 对第 86.3 节积 Einstein 模型，取 $n_1=n_2=2$、$\lambda_1=1,\lambda_2=-1$。计算 $R(0)$、$R'(0)$、$V(t)/V(0)$，并说明初始标量曲率为零与 Ricci 平坦并不等价。

</div>

<div data-mb-exercise="ch86-ex03">

**练习 86.3。** 当初始度量为 Einstein 时，直接对 (86.8) 验证静态解；再对 $g(t)=(1-2\lambda t)g_0$ 做归一化时间变换，验证所得度量确为 $g_0$。

</div>

<div data-mb-exercise="ch86-ex04">

**练习 86.4。** 在给定归一化 Ricci 流 $\widehat g(s)$ 上，若某时刻的标量曲率在空间上为常数，证明此时 $\widehat r'\ge0$，并刻画取等条件。为什么不能把该时刻结论自动扩展成全时间的同一符号？

</div>

<div data-mb-exercise="ch86-ex05">

**练习 86.5。** 设 $R_0>0$。如果初始标量曲率下界为 $R_0$ 且体积比较式 (86.7) 在某个 $t_1>0$ 精确取等，证明在 $[0,t_1]$ 上 Ricci 张量处处等于 $R(t)g(t)/n$ 且 $R(t)=y(t)$。进而求整个度量族的显式缩放。

</div>

[查看本章题解](SOLUTIONS.md#第八十六章)
