# 第十九章　真实薄膜会在多近的地方重新变成三维库仑场

上一章的零厚度介电片，在足够靠近点电荷时给出对数势。若点电荷其实在一层有厚度的材料中，离它极近的测试电荷根本还没感觉到两道边界，就不应该看到零厚度的对数奇点。本章从有限薄膜的横向模态通量开始，展示高介电率与厚度必须怎样一起缩放，才会得到非平凡的介电片。对称夹层中还能把各次镜像拼成积分，精确看出厚度尺度处的交叉规律和两个极限为何不能互换。

## 19.1　中心电荷的两侧通量相加

设薄膜厚 $h>0$，介电率 $\varepsilon_f$，顶、底外介质分别为 $\varepsilon_+,\varepsilon_->0$。电荷 $Q$ 位于薄膜中心 $z=0$；取横向波数 $k$ 并写中心面的 Fourier 势为 $\widehat\varphi_h$。向任一侧从中心走到最近界面，用第十七章同样的双曲函数传递，得到从中心流向该半边的归一化通量系数
$$
D_i(k)=\varepsilon_f k
\frac{\varepsilon_i+\varepsilon_f\tanh(kh/2)}
     {\varepsilon_f+\varepsilon_i\tanh(kh/2)},\qquad i\in\{+,-\},\qquad
\widehat\varphi_h=\frac{Q}{D_++D_-}.
\tag{19.1}
$$
确切地说，以从中心向外的坐标 $s\in[0,h/2]$，边界有 $u'(h/2)=-k(\varepsilon_i/\varepsilon_f)u(h/2)$；将 $u=A\cosh(ks)+B\sinh(ks)$ 代入，则 $D_i=-\varepsilon_f k B/A$。在源面通过小柱的 Gauss 定律，流出上、下两面的位移通量之和等于 $Q$ 的横向 Fourier 值，故分母取和而不是差。

**命题 19.1（低厚度、高介电乘积的片极限）。** 令 $\varepsilon_f=\chi_s/h$，$\chi_s>0$ 固定。对 $k>0$ 固定，
$$
D_i(k)\longrightarrow k(\varepsilon_i+\chi_s k/2),\qquad
\widehat\varphi_h\longrightarrow\frac{Q}{(\varepsilon_++\varepsilon_-)k+\chi_s k^2}.
\tag{19.2}
$$
这不是所有 $k$ 上的相对一致近似。

**证明。** 把 (19.1) 中分式的分母除以 $\varepsilon_f$，然后用 $\tanh(kh/2)=kh/2+O(k^3 h^3)$。在有界的 $k$ 区间内，分子是 $\varepsilon_i+\chi_s k/2+O(h^2 k^3)$，新分母是一加 $O(h^2 k)$。两侧合并即得到第十八章的片乘子。反过来固定 $h$、取 $k\to\infty$，$D_i\sim\varepsilon_f k$，因此有限层的短波乘子是 $Q/(2\varepsilon_f k)$，不是片乘子的 $Q/(\chi_s k^2)$。证毕。

## 19.2　对称夹层的镜像和如何趋成积分

现令两侧介质相同，$\varepsilon_+=\varepsilon_-=\varepsilon_e$。取 $h$ 足够小使 $\varepsilon_f>\varepsilon_e$。设 $p_h=(\varepsilon_f-\varepsilon_e)/(\varepsilon_f+\varepsilon_e)\in(0,1)$，$G_h(r)=\varphi_h(r)/Q$ 指每单位源电荷的核，由 (19.1) 整理得
$$
\widehat G_h(k)=\frac{1}{2\varepsilon_f k}
       \frac{1+p_h e^{-kh}}{1-p_h e^{-kh}},\qquad
G_h(r)=\frac{1}{4\pi\varepsilon_f}
          \left[\frac1r+2\sum_{n=1}^\infty
              \frac{p_h^n}{\sqrt{r^2+n^2h^2}}\right],\quad r>0.
\tag{19.3}
$$
第二式用几何级数以及和 (18.2) 相同的 Bessel 反演。可先加 Abel 因子，再由 $p_h<1$ 及 $r>0$ 的绝对控制去掉因子；第 $n$ 项是距中面 $nh$ 上下两个有效镜像的总贡献。

**定理 19.1（离开源点的真实空间片极限）。** 在 (19.2) 的缩放下，令 $r_0=\chi_s/(2\varepsilon_e)$，$G_{\rm sheet}$ 为 (18.2) 的单位电荷核。对任意固定 $r_{\min}>0$，有
$$
G_h(r)=G_{\rm sheet}(r)+O_{r_{\min}}(h^2)\qquad(r\geq r_{\min},\ h\downarrow0).
\tag{19.4}
$$

**证明。** 记 $\kappa_h=-h^{-1}\log p_h$。因 $p_h=(\chi_s-\varepsilon_e h)/(\chi_s+\varepsilon_e h)$，Taylor 展开给 $\kappa_h=r_0^{-1}+O(h^2)$。令 $f(z)=e^{-\kappa_h z}/\sqrt{r^2+z^2}$，(19.3) 是 $(2\pi\chi_s)^{-1}$ 乘半直线上的梯形和 $h[\tfrac12f(0)+\sum_{n\geq1}f(nh)]$。梯形和与积分的差由 $C h^2\int_0^\infty |f''|$ 控制：每个长 $h$ 的子区间将 $f$ 减去线性插值，再用二阶导数的积分表示即可。$\kappa_h$ 远离零且 $r\geq r_{\min}$ 时，导数积分一致有界。指数的速率换成 $1/r_0$ 也只付出 $O(h^2)$，因为速率的一阶导数在积分中由 $z e^{-c z}/r_{\min}$ 支配。最后令 $z=r_0t$，所得积分正好是 (18.2)。证毕。

## 19.3　距离和厚度同阶，不能拿外层公式硬代

固定非零 $h$，令 $r\downarrow0$，(19.3) 的镜像和有有限极限，但真源项仍为 $1/(4\pi\varepsilon_f r)$。为了看到过渡，令 $r=h\varrho$，其中 $\varrho>0$ 固定。

**命题 19.2（厚度尺度的内层剖面）。** 对称并取 $\varepsilon_f=\chi_s/h$ 时，
$$
\lim_{h\downarrow0}
\left[2\pi\chi_s G_h(h\varrho)-\log(r_0/h)\right]
=\mathcal C(\varrho):=\frac{1}{2\varrho}+
        \sum_{n=1}^\infty\left(\frac{1}{\sqrt{\varrho^2+n^2}}-\frac1n\right).
\tag{19.5}
$$
$\mathcal C(\varrho)=1/(2\varrho)+O(\varrho^2)$ 当 $\varrho\downarrow0$，且 $\mathcal C(\varrho)=\log(2/\varrho)-\gamma_{\rm E}+O(\varrho^{-2})$ 当 $\varrho\to\infty$。

**证明。** 用 (19.3) 并在求和中加减 $p_h^n/n$：加出来的是 $-\log(1-p_h)=\log(r_0/h)+o(1)$。余下的差由 $\varrho^2/(2n^3)$ 控制，可逐项令 $p_h\to1$，也给小 $\varrho$ 的界。大 $\varrho$ 时，对 $f(z)=(\varrho^2+z^2)^{-1/2}$ 在 $[0,N]$ 用单位步长的梯形求积，误差由 $C\int_0^N|f''|\leq C'\varrho^{-2}$ 控制。$\int_0^N f=\operatorname{arsinh}(N/\varrho)$，而 $\sum_{n=1}^N1/n-\log N\to\gamma_{\rm E}$。带上零端点半权并令 $N\to\infty$，最后一个端点的半权差趋零，合成所给大 $\varrho$ 展开。证毕。

在外尺度固定 $r>0$ 再令厚度变小，看到的是对数屏蔽片；深入到 $r/h\ll1$ 时，内层剖面里的 $1/(2\varrho)$ 则是原来那支三维核。此区分来自一个具体边值问题，并不声称连续介质模型本身能描述小到任意程度的材料。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1（薄膜其实不存在时）。** 在 (19.1) 令 $\varepsilon_f=\varepsilon_+=\varepsilon_-$，保留任意厚度 $h$。计算中心内点的波数响应与片上实空间势，不把一个假界面当作镜像源。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2（只缩厚度，不升介电率）。** 固定所有介电率，令 $h\downarrow0$。计算每个固定波数看到的中心面势，并解释与 (19.2) 相比缺少哪一项。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3（远距离读出的总镜像权重）。** 在对称有限膜上固定 $h,\varepsilon_f>\varepsilon_e$，由 (19.3) 求 $\lim_{r\to\infty}rG_h(r)$，再与 $r\downarrow0$ 时的同类极限对照。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4（用内层精确比对外插对数）。** 令 $r=h\varrho$。比较 $2\pi\chi_s[G_h(h\varrho)-G_{\rm sheet}(h\varrho)]$ 在 $h\downarrow0$ 时的极限，并讨论之后 $\varrho\downarrow0$ 和 $\varrho\to\infty$ 的差别。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5（不能交换的高波数极限）。** 对称并取 $\varepsilon_f=\chi_s/h$，令 $k=K/h$、$K>0$ 固定。计算 $\widehat G_h(k)/\widehat G_{\rm sheet}(k)$ 的极限，解释为什么固定波数收敛并不保证在核心尺度下相对误差变小。

</div>
