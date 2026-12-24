# 第一百三十三章 Kolmogorov–Riesz 紧致性：平移模、空间尾与有限秩投影

在有限维空间中有界集合自动相对紧，但在 $L^p(\mathbb R^d)$ 这样的无限维空间，范数有界的函数可以不断向无穷远平移，也可以在越来越细的尺度上振荡。Kolmogorov–Riesz 紧致性判据将这两种失败分别量化为空间尾和一致平移连续性。本章证明其充要条件，并构造显式有限秩分片平均算子。这使抽象的紧致性判据变成可以核对的逼近误差预算。

## 133.1 单个 Lᵖ 函数的两个消失量

设 $1\le p<\infty$，空间为 $L^p(\mathbb R^d)$，$\tau_h f(x)=f(x+h)$。对每个固定 $f$，
$$
\|1_{\{|x|_\infty>R\}}f\|_p\to0\quad(R\to\infty),\qquad
\|\tau_hf-f\|_p\to0\quad(h\to0).
$$
第一个结论是 $|f|^p\in L^1$ 的积分尾收敛。第二个结论可先对光滑紧支撑函数验证：函数一致连续，$h$ 小时非零区域保持在一个固定紧集，因此 $L^p$ 差趋零。再利用光滑紧支撑函数在 $L^p$ 的稠密性和平移等距性推广：任取近似 $g$，
$$
\|\tau_h f-f\|_p\le2\|f-g\|_p+\|\tau_h g-g\|_p,
$$
先选 $g$，再令 $h\to0$。注意全空间的稠密性只对有限 $p$ 使用；$L^\infty$ 不具有一般的范数平移连续性，例如阶跃函数任意非零小位移都会产生一致范数为一的差。

对一组函数 $\mathcal F$，真正有意义的是这两个量是否对集合一致消失，而不只是分别对每个函数消失。定义
$$
B=\sup_{f\in\mathcal F}\|f\|_p,\quad
A(R)=\sup_{f\in\mathcal F}\|1_{\{|x|_\infty>R\}}f\|_p,\quad
\omega(\delta)=\sup_{\substack{f\in\mathcal F\\|h|_\infty\le\delta}}\|\tau_hf-f\|_p.
$$

## 133.2 紧集的必要条件

**命题。** 若 $\mathcal F$ 在 $L^p$ 中相对紧，则 $B<\infty$、$A(R)\to0$、$\omega(\delta)\to0$。

证明：相对紧集合有界且全有界。任取 $\epsilon>0$，存在有限个中心 $g_1,\dots,g_m$ 使每个 $f\in\mathcal F$ 到某中心的距离小于 $\epsilon$。截断是压缩映射，故
$$
\|1_{\{|x|_\infty>R\}}f\|_p\le\epsilon+\max_i\|1_{\{|x|_\infty>R\}}g_i\|_p.
$$
有限中心的尾均趋零，取统一足够大的 $R$，得 $A(R)\le2\epsilon$。同样平移等距性给
$$
\|\tau_hf-f\|_p\le2\epsilon+\max_i\|\tau_h g_i-g_i\|_p.
$$
由有限个中心的平移连续性，小 $\delta$ 时 $\omega(\delta)\le3\epsilon$。令 $\epsilon\downarrow0$ 即证。

证明关键是有限网：将每个中心自身的结论提升为整个集合的一致结论。这一机制适用于许多其他紧集上的连续算子族。

## 133.3 分片平均的定量误差

取边长 $\ell>0$ 的半开立方体网格 $Q_k=\ell(k+[0,1)^d)$，$k\in\mathbb Z^d$。定义分片平均
$$
P_\ell f=\sum_k \left(\frac1{|Q_k|}\int_{Q_k} f(y)\,dy\right)1_{Q_k}.
$$
因 $p\ge1$，$f$ 在有限测度立方体上可积，由 Jensen，
$$
\|P_\ell f\|_p^p\le\sum_k\int_{Q_k}|f|^p=\|f\|_p^p.
$$
因此这是范数不超过一的线性投影（值域无限维）。同时，在每个立方体上
$$
\left|f(x)-\frac1{|Q_k|}\int_{Q_k}f(y)dy\right|^p
\le \ell^{-d}\int_{Q_k}|f(x)-f(y)|^pdy.
$$
在 $x$ 上积分并加总，令 $h=y-x$。若 $x,y$ 同一立方体，必有 $|h|_\infty\le\ell$；删去同立方体的额外限制只增大积分。由 Tonelli 得
$$
\begin{aligned}
\|f-P_\ell f\|_p^p
&\le \ell^{-d}\int_{[-\ell,\ell]^d}\int_{\mathbb R^d}|f(x)-f(x+h)|^p dx\,dh\\
&\le 2^d\sup_{|h|_\infty\le\ell}\|\tau_hf-f\|_p^p.
\end{aligned}
$$
这不是纯存在性结论，而是一条明确的统一误差界。取 $\mathcal F$ 的上确界，即 $\sup_\mathcal F\|f-P_\ell f\|_p\le2^{d/p}\omega(\ell)$。

## 133.4 充分性与 Kolmogorov–Riesz 判据

**定理。** 对 $1\le p<\infty$，$\mathcal F\subset L^p(\mathbb R^d)$ 相对紧当且仅当
$$
B<\infty,\qquad A(R)\longrightarrow0,\qquad \omega(\delta)\longrightarrow0.
$$
必要性已证。证明充分性：选择 $R>0$、$\ell>0$，保留所有与闭立方体 $[-R,R]^d$ 相交的网格立方体，记其并为 $E_{R,\ell}$；集合由有限个立方体组成，且包含 $[-R,R]^d$（至多差边界零测集），又包含于 $[-R-\ell,R+\ell]^d$。定义有限秩线性算子
$$
P_{R,\ell}f=1_{E_{R,\ell}}P_\ell f.
$$
它的值域由这些有限个示性函数张成，范数不超过一。因为截断区域是网格单元的并，Jensen 在被删去的单元上给
$$
\|P_\ell f-P_{R,\ell}f\|_p
=\|1_{E_{R,\ell}^c}P_\ell f\|_p
\le\|1_{E_{R,\ell}^c}f\|_p\le\|1_{\{|x|_\infty>R\}}f\|_p.
$$
于是对于整组函数，
$$
\boxed{\sup_{f\in\mathcal F}\|f-P_{R,\ell}f\|_p
\le 2^{d/p}\omega(\ell)+A(R).}
$$
任取误差 $\epsilon>0$，先选大 $R$ 使尾小、再选小 $\ell$ 使平移项小，右边可不超过 $\epsilon/2$。投影后的集合在有限维空间有界球（半径至多 $B$），故存在有限 $\epsilon/2$ 网。原集合由三角不等式也有有限 $\epsilon$ 网，因而全有界；$L^p$ 完备性意味着其闭包紧。证毕。

## 133.5 导数控制及反例

若 $f\in C_c^1(\mathbb R^d)$，由线段积分 $f(x+h)-f(x)=\int_0^1 \nabla f(x+sh)\cdot h\,ds$，Minkowski 及平移等距给
$$
\|\tau_hf-f\|_p\le |h|_2\|\nabla f\|_p.
$$
这可由稠密逼近推广到 $C_c^\infty$ 在 $\|f\|_p+\|\nabla f\|_p$ 下的闭包。故如果 $\mathcal F$ 的函数和梯度 $L^p$ 范数有统一上界且支撑都在同一有界盒内，则三条件满足，得到 $L^p$ 相对紧。这是一种直接的紧致嵌入证明：不仅有紧致性，还能由网格尺度估计统一投影残差。

三个条件的作用可以分别从反例看出。若 $f_n$ 是一个非零紧支撑函数向远处平移，则范数有界、平移模一致消失，但空间尾不一致消失。若 $f_n(x)=1_{(0,1)}(x)e^{2\pi i n x}$（一维），则范数恒为一且空间尾统一消失；取 $h_n=1/(2n)$，在重叠区间 $(0,1-h_n)$ 上两函数相差相反相位，故平移差的 $L^p$ 范数至少 $2(1-h_n)^{1/p}$，一致平移连续性失败。若仅取 $\{n f:n\ge1\}$，范数有界性直接失败；因此不能把紧致性混同于单个函数的尾或平移性质。

## 习题

<div data-mb-exercise="ch133-ex01">

证明单个 $L^p$ 函数的平移范数连续性，并用有限网证明相对紧集合的统一尾界与平移模消失。

</div>
<div data-mb-exercise="ch133-ex02">

证明全网格分片平均算子的压缩性及定量平移误差界，核对 $2^{d/p}$ 的来源。

</div>
<div data-mb-exercise="ch133-ex03">

构造有限秩截断分片平均算子，并严格完成 Kolmogorov–Riesz 判据的充分性证明。

</div>
<div data-mb-exercise="ch133-ex04">

证明梯度范数控制平移误差，从而推导固定有界支撑的一阶 Sobolev 有界类在 $L^p$ 中相对紧。

</div>
<div data-mb-exercise="ch133-ex05">

分别用平移的紧支撑函数、高频振荡函数说明空间尾与平移模的必要性，精确核对振荡反例中的平移差下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
