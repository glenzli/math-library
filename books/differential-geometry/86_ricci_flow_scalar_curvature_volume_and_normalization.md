# 第八十六章　让度量从内在曲率出发演化，体积与标量曲率怎样改变

平均曲率流通过在环境中移动曲面来改变它的度量。若一个流形并不选定环境，也可以让自己的 Ricci 张量决定度量如何变化。第四十四到四十七章已经从孤子和能量泛函认识过 Ricci 流。本章补足其中的基础演化估计：从任意度量变分的公式出发求标量曲率，并说明归一化为何相当于同时改变时间尺度和长度单位。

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
标量曲率的变化包括空间扩散以及非负的二次反应项。第二式说明局部体积元的缩小并不是只取决于正截面曲率；它取决于当前点处全部 Ricci 曲率的迹。标量曲率若为负，局部体积元反而增大。

令 $V(t)=\int_MdV_g$、$r(t)=V(t)^{-1}\int_M R\,dV_g$，由 (86.2) 得
$$
 V'=-rV,\qquad
 \frac d{dt}\int_MR\,dV_g=\int_M(2|\operatorname{Ric}|^2-R^2)dV_g .
 \tag{86.3}
$$
在第二个等式中，紧闭性用于消去 $\int\Delta R$，而 $-R^2$ 正是变化中的体积元贡献。即使 (86.2) 的反应项非负，也不能据此认为所有维数的总标量曲率或体积都会单调增加。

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

由 $V'/V=-r\le-y(t)$ 再积分，有
$$
 V(t)\le V(0)(1-2R_0t/n)^{n/2}.
 \tag{86.7}
$$
对于初始负下界，这个估计变成多项式的体积增长上界；不能把它误读为负曲率度量一定在每个方向同倍率扩张。

## 86.3 精确模型：Einstein 因子可以各自改变尺度

若 $g_0$ 是 Einstein 度量，$\operatorname{Ric}_{g_0}=\lambda g_0$，则取 $c(t)=1-2\lambda t>0$ 和 $g(t)=c(t)g_0$。常数倍度量具有相同的 Levi-Civita 联络和同一个 $(0,2)$ Ricci 张量，故 $g_t=-2\lambda g_0=-2\operatorname{Ric}_{g(t)}$。它的标量曲率与体积为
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
这些量在空间上都是常数，直接微分可核对 (86.2)。当两个 Einstein 常数符号不同，两个因子的长度尺度会朝完全不同的方向变化，单看标量曲率的迹并不能恢复这两个方向各自的变化。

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
这正是固定总体积的归一化 Ricci 流。对于此方程的任意给定光滑解，体积元变化率为 $(\widehat r-\widehat R)dV_{\widehat g}$，对全流形积分为零。这并不要求每一点的体积密度都不变。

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
