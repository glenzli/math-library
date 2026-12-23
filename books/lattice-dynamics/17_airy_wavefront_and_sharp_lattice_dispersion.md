# 第十七章　弹簧链的 Airy 波前与最慢衰减

上一章把一个初始位移冲激变成了贝塞尔函数。现在只挑离每个时刻的最快群速位置不远的格点观察。普通驻相估计会在这里遇到一个困难：控制振幅的二阶相位导数消失了，最先留下的是三次项。因此前沿不是一般内部格点的平方根尺度，而有一个更宽的三次根过渡层。本章从原积分直接导出这个层的 Airy 波形，随后给出对所有格点统一成立的衰减界，并说明为何不能把该界的幂指数整体提高。

## 17.1 波前坐标与目标极限

仍设格距为一，\(c>0\)，\(C_j(t)=J_{2|j|}(2ct)\)。先看右侧 \(j\ge0\)，令
\[
 z=2ct,\qquad N=2j,\qquad L=(ct)^{1/3},\qquad \alpha=\frac{2(j-ct)}{L}.
\]
这使贝塞尔相位拆成
\[
 N\theta-z\sin\theta=\alpha L\theta+2L^3(\theta-\sin\theta).
\]
定义
\[
 \operatorname{Ai}(a)=\frac{1}{2\pi}\lim_{R\to\infty}
                 \int_{-R}^{R} e^{i(aw+w^3/3)}\,dw .
\]
这个对称极限是振荡积分，不是绝对收敛积分。对 \(a\) 在有界区间内，尾段相位导数 \(a+w^2\) 远离零并在每个半轴单调，分部积分给出一致的尾界，所以下面的展开使用的是连续函数 \(\operatorname{Ai}\)。

**定理（右前沿的统一 Airy 近似）。** 对每个固定 \(A>0\)，当 \(t\to\infty\) 且 \(|\alpha|\le A\) 时，
\[
 L C_j(t)=\operatorname{Ai}(\alpha)+O_A(L^{-1/2}).
\]
左侧由 \(C_{-j}=C_j\) 给出同样的过渡层。

**证明。** 先记一个尾估计：若相位 \(\phi\) 的导数在区间上单调且 \(\phi'\ge\mu>0\)，则
\[
 \left|\int_a^b e^{i\phi(\theta)}\,d\theta\right|\le2/\mu.
\]
因为写成 \((i\phi')^{-1}(e^{i\phi})'\) 分部积分，两端项与 \(1/\phi'\) 的总变化之和恰为 \(2\max(1/\phi')\)。若 \(\phi'\le-\mu\)，对 \(-\phi\) 取共轭得到同一界。

记贝塞尔相位为 \(\phi(\theta)\)。在 \([0,\pi]\) 上，
\[
 \phi'(\theta)=\alpha L+2L^3(1-\cos\theta),\qquad
 \phi''(\theta)=2L^3\sin\theta\ge0.
\]
用 \(1-\cos\theta=2\sin^2(\theta/2)\ge2\theta^2/\pi^2\)，在 \([R/L,\pi]\) 上得 \(\phi'\ge L(4R^2/\pi^2-A)\)。因此 \(R\) 充分大时，这个尾积分乘 \(L\) 后为 \(O_A(R^{-2})\)；负端是共轭。对 Airy 积分在 \(|w|\ge R\) 也同样用 \(a+w^2\ge R^2-A\)，得到 \(O_A(R^{-2})\) 的一致尾界。

在中段改用 \(w=L\theta\)。泰勒余项给
\[
 \phi(w/L)=\alpha w+w^3/3+O(|w|^5/L^2).
\]
对两种指数的差用 \(|e^{iv}-e^{iu}|\le|v-u|\)，在 \([-R,R]\) 上积分得到 \(O(R^6/L^2)\)。令 \(R=L^{1/4}\)，尾段与中段误差都为 \(O_A(L^{-1/2})\)，证毕。

所以前沿位移的量级是 \(t^{-1/3}\)，其有效宽度为 \(t^{1/3}\) 格，而中心仍沿 \(ct\) 运动。这是近前沿的一致估计，并不声称任意格点都可直接用这一 Airy 近似。更精细的贝塞尔转折渐近可参看 [Olver 的大阶贝塞尔展开](https://doi.org/10.1017/S030500410002781X)。

## 17.2 任意格点上的衰减，以及该界为何不能提高

**定理（全格点统一色散界）。** 存在绝对常数 \(K_0\) 使
\[
 \sup_{j\in\mathbb Z}|C_j(t)|\le K_0(1+ct)^{-1/3}\qquad(t\ge0).
\]
当 \(ct\to\infty\) 时，该上界的 \(1/3\) 幂次是最优的。

**证明。** 对 \(z=2ct\ge1\)，考察 \([0,\pi]\) 上的相位 \(N\theta-z\sin\theta\)。置 \(\varepsilon=z^{-1/3}\le1\)，两端长度总计 \(2\varepsilon\) 的区间可用被积函数模为一直接估计。中段 \([\varepsilon,\pi-\varepsilon]\) 上 \(\phi''\ge(2/\pi)z\varepsilon=:\gamma\)，所以 \(\phi'\) 单调递增。满足 \(|\phi'|\le\sqrt\gamma\) 的子区间长至多 \(2/\sqrt\gamma\)；其余至多两段，各用上一节的一阶导数界 \(2/\sqrt\gamma\)。于是中段贡献至多 \(6/\sqrt\gamma=O(z^{-1/3})\)，这与 \(N\) 无关。负半区用共轭；其余小 \(t\) 用积分直接给 \(|C_j|\le1\)。

为证最优性，选最接近 \(ct\) 的整数 \(j(t)\)，此时 \(\alpha\to0\)，因此 \(L C_{j(t)}(t)\to\operatorname{Ai}(0)>0\)。所需正性可直接核对：令 \(u=w^3/3\)，则
\[
 \operatorname{Ai}(0)=\frac{3^{-2/3}}{\pi}
              \int_0^\infty u^{-2/3}\cos u\,du
 =\frac{3^{-2/3}}{\pi}\Gamma(1/3)\cos(\pi/6)>0.
\]
最后等号先加阻尼 \(e^{-\varepsilon u}\)；Gamma 积分为
\(\Gamma(1/3)(\varepsilon-i)^{-1/3}\)，其在右半平面的公式由正实参数的换元和解析延拓得到。最后取实部并令 \(\varepsilon\downarrow0\)：尾上权 \(u^{-2/3}e^{-\varepsilon u}\) 单调，分部积分把从 \(R\) 到无穷的尾一致夹在常数倍 \(R^{-2/3}\) 内。于是可以还原无阻尼的积分。前沿的这一列格点给出与全格点上界同阶的下界。

## 习题

<div data-mb-exercise="ch17-ex01">

若恢复物理格距 \(d>0\)，从位置 \(x=dj\) 读出波前中心与尺度。对固定 \(\beta\)，取 \(j(t)\) 为 \(ct+\beta(ct)^{1/3}\) 的最近整数，求 \((ct)^{1/3}C_{j(t)}(t)\) 的极限。

</div>

<div data-mb-exercise="ch17-ex02">

令 \(H(v)=v\operatorname{arcosh}v-\sqrt{v^2-1}\)，\(v\ge1\)。求 \(v\downarrow1\) 时 \(H(v)\) 的第一个非零阶，说明上一章锥外指数在 \(j-ct\) 为 \(t^{1/3}\) 阶时为何只剩常数量级。

</div>

<div data-mb-exercise="ch17-ex03">

对任意绝对可和初位移 \(g\) 和零初速度，证明 \(\sup_j|u_j(t)|\le K_0(1+ct)^{-1/3}\|g\|_{\ell^1}\)。若此上界对所有 \(g\) 都成立，能否将 \(1/3\) 换成更大的幂？

</div>

<div data-mb-exercise="ch17-ex04">

取固定的有限支撑初位移 \(g\) 与零初速度。在右前沿的有界 \(\alpha\) 范围中，求 \(L u_j(t)\) 的主要项。给一个主要项消失的非零初位移。

</div>

<div data-mb-exercise="ch17-ex05">

研究相邻的反号冲激 \(g=\delta_0-\delta_1\)。证明当 \(j\ge1,\ |\alpha|\le A\) 时，随着 \(t\to\infty\) 有
\[
 L^2[C_j(t)-C_{j-1}(t)]-2\operatorname{Ai}'(\alpha)\ \longrightarrow\ 0
\]
且在该范围一致。可在原相位上加入因子 \(1-e^{-2i\theta}\)，再做带振幅的尾估计。

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
