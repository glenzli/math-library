# 第九十章　Pastur 方程的实轴边界：怎样找出变形谱的各段支撑

上一章证明了确定背景叠加 GUE 的极限谱由 Pastur 方程唯一确定。不过仅给出复平面上的自洽式还不直接告诉我们谱在实轴上的哪些区间有密度。若背景是有限个带权原子，可以构造一个单调的实坐标变换：在辅助横坐标上先解出一个非负高度，再将曲线投回真实谱轴。高度的正负恰好决定连续谱是否存在，并给出一个计算支撑边界的确定方法。

## 90.1　将自洽方程写成辅助变量形式

设背景分布为
$$
\nu=\sum_{j=1}^J p_j\delta_{b_j},\qquad b_1<\cdots<b_J,\quad p_j>0,\quad\sum_jp_j=1.
$$
令 $m(z)$ 为定理 89.4 所给的极限 Stieltjes 变换，$m_\nu(w)=\int(b-w)^{-1}d\nu(b)$。定义辅助复变量 $\omega(z)=z+m(z)$，则
$$
m(z)=m_\nu(\omega(z)),\qquad z=\omega(z)-m_\nu(\omega(z)).
\tag{90.1}
$$
对 $\omega=u+iv,\ v>0$，令
$$
I(u,v)=\sum_{j=1}^J\frac{p_j}{(b_j-u)^2+v^2}.
$$
取虚部，若 $z=x+i\eta$，便有
$$
\operatorname{Im}m(z)=v I(u,v),\qquad \eta=v(1-I(u,v)).
\tag{90.2}
$$
因此在上半平面，辅助变量总有 $v>\eta>0$ 且 $I(u,v)<1$。这也揭示了实轴边界可能出现两类情况：若 $v$ 仍为正，必须有 $I=1$；若 $v=0$，只要求相应的极限 $I\le1$。

## 90.2　由实辅助坐标确定非负高度

在 $v=0$ 定义 $I(u,0)=\sum_j p_j/(b_j-u)^2$，若 $u$ 为某原子位置则取 $+\infty$。对每个 $u\in\mathbb R$ 令
$$
v(u)=
\begin{cases}
\text{满足 }I(u,v)=1\text{ 的唯一正数 }v,& I(u,0)>1,\\
0,& I(u,0)\le1 .
\end{cases}
\tag{90.3}
$$
这是良定义的：当 $v>0$ 时，$I(u,v)$ 严格随 $v$ 下降并在无穷远趋零，且其在零端的极限是所定义的 $I(u,0)$。

**引理 90.1（辅助高度与真实谱坐标）。** $v(u)$ 连续，$0\le v(u)\le1$。令
$$
\chi(u)=u-\operatorname{Re}m_\nu(u+iv(u))
=u-\sum_j p_j\frac{b_j-u}{(b_j-u)^2+v(u)^2}.
\tag{90.4}
$$
则 $\chi$ 是从 $\mathbb R$ 到 $\mathbb R$ 的严格递增连续双射。

**证明。** 若 $v(u)>0$，由 $1=I(u,v)\le v^{-2}$ 得 $v\le1$。在正高度区域，$\partial I/\partial v=-2v\sum_j p_j/[(b_j-u)^2+v^2]^2<0$，故隐函数定理给 $v(u)$ 连续且可微，包含任何原子位置本身（那里必有正高度）。在零高度区域，每点不是原子，且 $I(u,0)\le1$。若 $u_k\to u$，从 $0\le v(u_k)\le1$ 取任意收敛子列；如果极限 $v_*>0$，则相应 $I(u_k,v(u_k))=1$ 最终成立，传递到极限得 $I(u,v_*)=1$，与 $I(u,0)\le1$ 及严格递减矛盾。因此所有这些极限为零，说明 $v(u)$ 在全实轴连续。由于 $v=0$ 时不可能碰到原子，$\omega=u+iv(u)$ 永远不等于任一 $b_j$，故 $\chi$ 连续。

在 $v=v(u)>0$ 的开区间上，记
$$
A=\sum_j\frac{p_j}{[(b_j-u)^2+v^2]^2},\qquad
B=\sum_j\frac{p_j(b_j-u)}{[(b_j-u)^2+v^2]^2}.
$$
由 $I=1$ 微分得到 $v'=B/(vA)$。又
$$
m_\nu'(u+iv)=\sum_j\frac{p_j}{(b_j-u-iv)^2}=1-2v^2A+2ivB.
$$
对 (90.4) 求导并取实部，
$$
\chi'(u)=\operatorname{Re}\big[(1-m_\nu'(u+iv))(1+iv')\big]
=2v^2A+\frac{2B^2}{A}>0.
\tag{90.5}
$$
在 $I(u,0)<1$ 的开区间上，$v=0$，直接求导给 $\chi'=1-I(u,0)>0$。剩余满足 $I(u,0)=1$ 的点只有有限个：该等式是有理函数方程，不恒成立（$u\to\infty$ 时 $I(u,0)\to0$），化为非零多项式故只有有限实根，原子本身不在其内。由 $\chi$ 的连续性及在其余各开区间严格递增，可知它在全实轴严格递增。最后 $|u|\to\infty$ 时 $v=0$ 且 $m_\nu(u)\to0$，故 $\chi(u)\to\pm\infty$，得双射。证毕。

## 90.3　边界 Stieltjes 变换与密度

**定理 90.2（有限原子背景的谱密度参数式）。** 由上一章 Pastur 方程得到的概率测度 $\mu$ 具有连续密度 $\rho$，满足
$$
\boxed{\quad \rho(\chi(u))=\frac{v(u)}{\pi},\qquad
\operatorname{supp}\mu=\overline{\{\chi(u):I(u,0)>1\}}.\quad}
\tag{90.6}
$$

**证明。** 固定真实谱坐标 $x\in\mathbb R$。定理 89.4 所给的 $m(x+i\eta)$ 满足 $|m(x+i\eta)|<1$（由练习 89.3 或 Cauchy–Schwarz 对 (89.4) 并取虚部得到）。于是 $\omega(x+i\eta)=x+i\eta+m(x+i\eta)$ 在 $\eta\downarrow0$ 时有界。取任何收敛子列，记极限 $\omega_*=u+iv$，$v\ge0$。如果 $v=0$ 且 $u$ 是某个原子 $b_j$，$m_\nu(\omega)$ 对应该原子的项 $p_j/(b_j-\omega)$ 会无界，其他项却保持有界（原子位置互异），与 $m(z)=m_\nu(\omega)$ 有界矛盾。故 $\omega_*$ 不是原子，得 $m_\nu(\omega)\to m_\nu(\omega_*)$。

由 (90.2) 和 $I<1$ 可知 $v>0$ 时 $I(u,v)=1$，$v=0$ 时 $I(u,0)\le1$。这两种恰好意味着 $v=v(u)$。再由 (90.1) 取实部得 $x=\chi(u)$。引理 90.1 的双射性确定唯一 $u=\chi^{-1}(x)$，因此任何子列极限相同，得到
$$
\lim_{\eta\downarrow0}\operatorname{Im}m(x+i\eta)=v(\chi^{-1}(x)).
$$
这里使用了 $\operatorname{Im}m=\operatorname{Im}\omega-\eta$。右端连续，因为 $\chi$ 是递增连续双射，故逆连续，而 $v$ 连续。

要从该边界值确立整个概率测度的密度，可取任意连续紧支撑测试函数 $f$。Stieltjes 变换的虚部除以 $\pi$ 是实 Poisson 核对 $\mu$ 的卷积，$\int f(x)\operatorname{Im}m(x+i\eta)dx/\pi\to\int f\,d\mu$，由近恒等卷积对 $f$ 一致收敛得到。另一方面 $\operatorname{Im}m\le |m|<1$，由支配收敛，该积分趋于 $\int f(x)v(\chi^{-1}(x))dx/\pi$。所以 $\mu$ 与这份连续密度定义的测度相同（两者在全部紧支撑连续函数上的积分相同）。密度为正当且仅当 $v(u)>0$，即 $I(u,0)>1$，从而支撑为所述集合的闭包。证毕。

这个表示特别适合有限离散背景：先在辅助轴上求 $I(u,0)>1$ 的区域，再由单调坐标 $\chi$ 映射即可得到真实谱区间。密度的平方根边缘、两段谱相接时的尖点等，都需要进一步分析 $I=1$ 附近的行为，下一章将在最简单的双原子情形中计算。

## 习题

[查看本章题解](SOLUTIONS.md#第九十章)

<div data-mb-exercise="ch90-ex01">

**习题 90.1。** 取单原子背景 $\nu=\delta_0$，直接求 $v(u)$ 及正高度区间内的 $\chi(u)$，用 (90.6) 恢复标准半圆律的实轴长度密度。

</div>

<div data-mb-exercise="ch90-ex02">

**习题 90.2。** 在单原子背景 $\nu=\delta_a$ 时，求出谱支撑的两个端点和最高密度所在坐标，并比较与 $\nu=\delta_0$ 的平移关系。

</div>

<div data-mb-exercise="ch90-ex03">

**习题 90.3。** 对有限原子背景，证明 $v(u)>0$ 时 $v(u)\le1$，并进一步证明若 $J>1$，则 $v(u)<1$。给出 (90.6) 密度的统一上界。

</div>

<div data-mb-exercise="ch90-ex04">

**习题 90.4。** 若背景 $\nu$ 关于零对称，证明 $v(-u)=v(u)$、$\chi(-u)=-\chi(u)$，因而变形谱密度也关于零对称。

</div>

<div data-mb-exercise="ch90-ex05">

**习题 90.5。** 给定有限原子背景，若辅助横坐标 $u$ 满足 $|u|>\max_j|b_j|+1$，证明 $v(u)=0$。说明为何不能由此把真实谱支撑端点直接认定为 $\pm(\max_j|b_j|+1)$。

</div>
