# 第九十九章　几何熵的下界如何约束一次热传播的放大能力

上一章从熵下界限制了低曲率球的体积塌缩。熵还能提供一条更直接的分析不等式：若一个函数把平方质量集中在很小区域，它的一次积分就偏小，能量则必须大。本章把这种量化关系写成 Nash 不等式，再应用到流上某个固定时刻的热传播。重点是分清随 Ricci 流演化的时间和冻结度量后额外引入的热时间。

## 99.1 把统一熵界转成局部的 Nash 不等式

设处于第九十八章的紧闭正向 Ricci 流，$n\ge3$，固定观察时刻 $t$ 及其度量 $g=g(t)$。由 (98.5)，所有 $0<\tau\le r_0^2$ 均有 $\mu(g,\tau)\ge m_*$。于是对于任意严格正归一函数 $\phi$（$\|\phi\|_2=1$），由 (98.1) 得
$$
 \int\phi^2\log\phi^2\,dV
  \le4\tau\int|\nabla\phi|^2dV+\tau\int R\phi^2dV
                         -m_*-\frac n2\log(4\pi\tau)-n .
 \tag{99.1}
$$
对任意实光滑函数 $f$ 非零，将 $|f|$ 正化为 $(f^2+\epsilon)^{1/2}$ 后再归一，可以使用同样估计。由于梯度平方为 $\frac{f^2}{f^2+\epsilon}|\nabla f|^2\le|\nabla f|^2$、原函数在零点的熵连续延拓，令 $\epsilon\downarrow0$，得到 (99.1) 对 $\phi=f/\|f\|_2$ 的版本（右侧以 $\phi$ 的梯度平方作上界）。零函数单独平凡。

设 $f$ 的非零部分落在标量曲率上界 $R\le K$ 的区域，$K$ 取任意该上界；在非零部分之外，曲率积分没有贡献，因此 $\int R\phi^2\le K_+=\max(K,0)$。令 $E=\int|\nabla\phi|^2$，$D=K_++r_0^{-2}>0$。取
$$
 \tau=\frac1{E+D}\le r_0^2 .
$$
代回 (99.1)，因为 $(4E+K_+)/(E+D)\le4$，
$$
 \int\phi^2\log\phi^2dV
    \le C_0+\frac n2\log(E+D),\qquad
 C_0=4-m_*-\frac n2\log(4\pi)-n .
 \tag{99.2}
$$

另一方面，在概率测度 $\phi^2dV$ 下对正随机变量 $1/|\phi|$ 用对数的 Jensen 不等式（零点的概率为零，且 $\phi^2\log\phi^2$ 取零延拓），有
$$
 \log\|\phi\|_1
 =\log\int_{\phi\ne0}\frac1{|\phi|}\phi^2dV
 \ge-\frac12\int\phi^2\log\phi^2dV .
$$
把它和 (99.2) 合并、乘以 $2/n$ 后指数化，
$$
 \|\phi\|_1^{-4/n}\le C_N(E+D),\qquad C_N=e^{2C_0/n}.
$$
最后还原归一化，得到
$$
 \boxed{
 \|f\|_2^{\,2+4/n}
    \le C_N\left(\int|\nabla f|^2dV+D\|f\|_2^2\right)\|f\|_1^{\,4/n}.
 }
 \tag{99.3}
$$
各范数与梯度都在固定时刻的度量 $g$ 上计算。$C_N$ 只依赖上一章的熵下界和维数，而 $D$ 依赖观察尺度及函数支持区域的标量曲率上界。这是一个在正向曲率流各已有时刻均有效的局部 Nash 型估计。它尚不是任意时变热解的传播估计，因为热解的支持可能立即离开曲率有界的区域。

## 99.2 说明非齐次项的尺度

在度量乘以 $a>0$ 的换单位下，$\|f\|_2^{2+4/n}$ 乘 $a^{n/2+1}$；而动能 $\int|\nabla f|^2dV$ 乘 $a^{n/2-1}$，$\|f\|_1^{4/n}$ 乘 $a^2$，所以齐次能量乘积同样乘 $a^{n/2+1}$。若观察半径同时乘 $\sqrt a$ 且 $K$ 乘 $a^{-1}$，则 $D$ 乘 $a^{-1}$，非齐次项亦有相同的总倍率。因此 (99.3) 是与 Ricci 流抛物尺度相容的估计；不能把固定背景单位下的低阶系数 $D$ 任意忽略。

例如在闭流形上取非零常数函数，梯度为零。代入 (99.3) 给 $V^{-2/n}\le C_N D$，其中 $V$ 为当前总体积（若标量曲率上界全局成立）。不含 $D$ 的版本会立即与常数函数矛盾。

## 99.3 在一个固定度量上的辅助热流

仍固定 $g=g(t)$，引入辅助时间 $\sigma\ge0$。设当前整个流形有 $R\le K$，所以 (99.3) 对任意函数都成立，而不再受支持限制。考虑
$$
 \partial_\sigma w=\Delta_g w,\qquad w(0)=w_0\ge0
$$
的光滑热解，记 $M_1=\int w_0\,dV$。这里的度量不随 $\sigma$ 变化，因此分部积分给 $\int w(\sigma)dV=M_1$，非负性由最大值原理保持。若 $M_1=0$，则 $w_0=0$ 全局，热解恒零，所以以下假设 $M_1>0$。

令 $Y(\sigma)=\int w(\sigma)^2dV>0$，则 $Y'=-2\int|\nabla w|^2dV$。由 (99.3)，
$$
 \int|\nabla w|^2dV
         \ge\frac{Y^{1+2/n}}{C_N M_1^{4/n}}-DY,
 \qquad
 Y'\le-\frac{2Y^{1+2/n}}{C_N M_1^{4/n}}+2DY .
$$
取 $Z=e^{-2D\sigma}Y$，得到
$$
 Z'\le-\frac{2e^{4D\sigma/n}}{C_N M_1^{4/n}}Z^{1+2/n}
                   \le-\frac{2}{C_N M_1^{4/n}}Z^{1+2/n}.
$$
因为 $D>0$、$Z>0$，对 $Z^{-2/n}$ 求导积分，得
$$
 Z(\sigma)^{-2/n}\ge Z(0)^{-2/n}
                          +\frac{4\sigma}{n C_N M_1^{4/n}}
                    \ge\frac{4\sigma}{n C_N M_1^{4/n}} .
$$
因而
$$
 \boxed{\|w(\sigma)\|_2
       \le e^{D\sigma}\left(\frac{n C_N}{4\sigma}\right)^{n/4}M_1
                                  \qquad(\sigma>0).}
 \tag{99.4}
$$
该估计把初始 $L^1$ 质量在正时间后转化为 $L^2$ 大小的界，即使初始 $L^2$ 范数很大也不需要放进最终常数。

## 99.4 用同一固定热方程的对偶获得一致范数上界

写 $H_\sigma$ 为固定度量 $g$ 的热半群。若初值可能变号，可用 $|h|$ 的光滑正化 $\sqrt{h^2+\epsilon^2}$ 作正初值比较：由最大值原理，
$$
 |H_\sigma h|\le H_\sigma\sqrt{h^2+\epsilon^2}.
$$
将 (99.4) 应用于右端并令 $\epsilon\downarrow0$，得到任意实光滑初值 $h$ 的
$\|H_\sigma h\|_2\le e^{D\sigma}(nC_N/(4\sigma))^{n/4}\|h\|_1$。

固定度量的热算子自身对称：对任意光滑 $f,h$，函数
$$
 r\longmapsto \int_M(H_r f)(H_{\sigma-r}h)dV,\quad 0\le r\le\sigma
$$
的导数为 $\int(\Delta H_r f)H_{\sigma-r}h-H_r f(\Delta H_{\sigma-r}h)dV=0$，由闭流形分部积分。因此 $\int(H_\sigma f)h=\int f(H_\sigma h)$。由 Cauchy–Schwarz 和 (99.4)，
$$
 \left|\int(H_\sigma f)h\,dV\right|
      \le e^{D\sigma}\left(\frac{n C_N}{4\sigma}\right)^{n/4}
                          \|f\|_2\|h\|_1 .
$$
令 $h$ 取为集中在任意一点附近的光滑正归一测试函数，结合 $H_\sigma f$ 的连续性，便得相同常数的 $L^2$ 到一致范数估计。再将时间 $\sigma$ 平分，用半群律 $H_\sigma=H_{\sigma/2}H_{\sigma/2}$，得到
$$
 \boxed{
 \|H_\sigma f\|_\infty
 \le e^{D\sigma}\left(\frac{n C_N}{2\sigma}\right)^{n/2}\|f\|_1 .
 }
 \tag{99.5}
$$
这给出固定几何切片上的 $L^1$ 至 $L^\infty$ 热传播界。例如在尺度 $\sigma\le r_0^2$ 且 $K r_0^2$ 有上界时，指数因子也可以被相应固定常数控制，主要的短时因子为 $\sigma^{-n/2}$。我们没有假设演化流上的正向热传播是对称算子；这里的对偶论证依赖度量在辅助时间 $\sigma$ 上固定。真正随 Ricci 流变化的热传播应使用第九十三章那样的双时间算子、共轭热测度及另外的估计。

## 习题

<div data-mb-exercise="ch99-ex01">

**练习 99.1。** 在任意闭度量上，取归一平方密度 $\phi^2dV$，证明 Jensen 导出的熵下界 $-2\log\|\phi\|_1$。求它在常绝对值归一函数上的等号，并核对 (99.3) 的所有范数指数。

</div>

<div data-mb-exercise="ch99-ex02">

**练习 99.2。** 取 $K\le0$ 且当前总体积 $V$ 有限，用 (99.3) 测试常函数推导 $V$ 相对于 $r_0^n$ 的下界。为何这是全局标量曲率上界的应用，而不是任意球内截断都可取作常量？

</div>

<div data-mb-exercise="ch99-ex03">

**练习 99.3。** 用 (99.3) 及第 98.3 节的半径选择和截断 $\psi$，在 $R\le r^{-2}$ 的小球上再推导一个局部不塌缩下界。允许常数比第 98.4 节粗，但必须明确其维数、$C_N$ 依赖。

</div>

<div data-mb-exercise="ch99-ex04">

**练习 99.4。** 对辅助热流的 $Z=e^{-2D\sigma}Y$，保留积分中的初始 $Z(0)^{-2/n}$，并利用 $e^{4D\sigma/n}$ 的精确积分，得到比 (99.4) 更细的时间估计。

</div>

<div data-mb-exercise="ch99-ex05">

**练习 99.5。** 在固定 Euclidean 空间中，直接用 Gaussian 热核给 $L^1$ 至 $L^\infty$ 的界，检查其时间指数与 (99.5) 的一致性。说明这个精确模型并不意味着紧闭流形中的非齐次低阶项应消失。

</div>

[查看本章题解](SOLUTIONS.md#第九十九章)
