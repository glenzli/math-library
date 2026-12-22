# 第五章　高温下，边界差异怎样一层层变小

上一章的低温正边界能让盒子中心保持很大的正磁化。现在用同一个二维近邻模型，比较两套可能处处不同的外部自旋。如果每次在同一个格点用同一个随机数重抽自旋，两盒何时会产生一个新的分歧？答案只与邻居的分歧有关。把一次重抽的影响系数算清楚，就能证明远处边界同时影响许多路径也不够强：高温下中心看不到它们，全格点上只剩一个 Gibbs 态，并且远隔两点的相关也会衰减。

## 5.1　只改一个邻居，条件概率最多改多少

沿用 (4.1)，仍取零场、$K\ge0$。固定除了 $x$ 之外的自旋，令 $S_x=\sum_{y\sim x}\widetilde\sigma_y$。只留下接触 $x$ 的四条键，得

$$
p_x(\widetilde\sigma)
:=\mu_\Lambda^\eta(\sigma_x=+1\mid\sigma_{\Lambda\setminus\{x\}})
=\frac{e^{K S_x}}{e^{K S_x}+e^{-K S_x}}
=\frac{1+\tanh(K S_x)}2,\qquad x\in\Lambda.
\tag{5.1}
$$

若某一位邻居从 $-1$ 改为 $+1$，令 $v$ 表示其余邻居贡献的总场，正值概率增加量为

$$
\frac{\tanh(v+K)-\tanh(v-K)}2
=\frac{\sinh(2K)}{\cosh(2v)+\cosh(2K)}
\le\tanh K .
\tag{5.2}
$$

最后一步分母用 $\cosh(2v)\ge1$，并用 $\sinh(2K)/(1+\cosh(2K))=\tanh K$。反向改变取同样的绝对值界。若两个邻居图案有多个分歧，逐个改过去再用三角不等式，就得到

$$
|p_x(\widetilde\sigma)-p_x(\widetilde\tau)|
\le\kappa\sum_{y\sim x}\mathbf 1_{\{\widetilde\sigma_y\ne\widetilde\tau_y\}},
\qquad \kappa=\tanh K .
\tag{5.3}
$$

邻居不是独立的，但 (5.3) 对每一对固定图案都成立，因此不需要它们独立。

## 5.2　同时重抽两个盒子，估计分歧的稳态

**定理 5.1（高温有限体积比较）。** 设 $\alpha=4\kappa<1$。在任一有限非空区域 $\Lambda$，对任意两个固定外部构型 $\eta,\xi$，令
$D=\{y\in\Lambda^c:\eta_y\ne\xi_y\}$。
存在两盒 Gibbs 分布的一个耦合 $(\sigma,\tau)$，使每个 $x\in\Lambda$ 的分歧概率 $d_x=\mathbb P(\sigma_x\ne\tau_x)$ 满足

$$
d_x\le \alpha^{\operatorname{dist}_1(x,D)}
\le \alpha^{\operatorname{dist}_1(x,\Lambda^c)} .
\tag{5.4}
$$

$\operatorname{dist}_1$ 是原格最短近邻步数。若 $D=\varnothing$，把第一项视为零。于是任意有限观察集 $S\subset\Lambda$ 有

$$
\left\|(\mu_\Lambda^\eta)_S-(\mu_\Lambda^\xi)_S\right\|_{\mathrm{TV}}
\le\sum_{x\in S}\alpha^{\operatorname{dist}_1(x,\Lambda^c)} .
\tag{5.5}
$$

这里总变差取所有事件的概率差的绝对值上确界。

**证明。** 从两盒各自的 Gibbs 分布的乘积分布出发，每一步均匀选一内部格点 $x$，两盒用同一个均匀随机数 $U\in[0,1]$；各自当 $U\le p_x$ 时令新自旋为 $+1$，否则为 $-1$。这叫单点热浴更新。对某一盒，它只按该盒的条件律重抽一个坐标，因而保持其 Gibbs 分布。在两盒上一起组成一个有限状态马尔可夫链。对前 $n$ 步的联合分布取平均，再取收敛子列，所得联合律平稳：平均分布一步前后的差只剩首、尾两项之差除以 $n$。其两个边缘仍然是原 Gibbs 分布。

在这个稳态耦合中，若更新的不是 $x$，其分歧不变；若更新的是 $x$，新分歧恰发生在 $U$ 落在两正值概率之间时。因此由平稳性及 (5.3)，

$$
d_x=\mathbb E|p_x(\widetilde\sigma)-p_x(\widetilde\tau)|
\le\kappa\sum_{y\sim x}d_y ,
\qquad
d_y=\mathbf 1_D(y)\quad(y\in\Lambda^c).
\tag{5.6}
$$

若一个点离 $D$ 至少 $r+1$ 步，每个邻居离 $D$ 至少 $r$ 步。先用 $d_y\le1$ 作为 $r=0$ 的界，再逐层归纳：内部点的上界从 $\alpha^r$ 变成 $4\kappa\alpha^r=\alpha^{r+1}$；不在 $D$ 中的外部点自己已有界零。$D$ 为空时可归纳任意深，最终也得到零。由 $D\subset\Lambda^c$ 得 (5.4) 的第二个不等式。从同一耦合看两边的 $S$ 构型，只要它们完全相同，任一事件的两个指示值就相同；不相同的概率用并集界控制，就是 (5.5)。证毕。

还有一个更细的走法估计。从 (5.6) 开始，对内部邻居继续代入，遇到外部就停止。记 $\mathcal W(x,D)$ 为起于 $x$、到 $D$ 才第一次走出 $\Lambda$ 的近邻步行集合，允许中途重走内部边，则

$$
d_x\le\sum_{\gamma\in\mathcal W(x,D)}\kappa^{|\gamma|}.
\tag{5.7}
$$

严格地说，只代入 $n$ 步时，已在 $n$ 步内离开的项给部分和；还留在盒内的项总权至多 $(4\kappa)^n$，因其末端 $d_y\le1$ 且每步最多四个选择。令 $n\to\infty$ 得式 (5.7)。它把路径的重复计入上界，不要求分歧真的沿着某一条固定路径传递。

**例 5.2（看不到任一边界）。** 当 $\tanh K=1/8$、$\Lambda=\Lambda_N$ 时，原点离盒外 $N+1$ 步。任意两种外部条件下原点为正的概率差不超过 $2^{-(N+1)}$。全正与全负的外部也不例外；两者的原点磁化相差不超过 $2^{-N}$，和前一章的统一正差形成对比。

## 5.3　盒子无限变大，只剩一个 Gibbs 态

**定理 5.3（高温唯一性及局部收敛）。** 若 $4\tanh K<1$，则全格点上只有一个满足 (4.4) 的 Gibbs 态 $\mu$。任意外部条件下的方盒分布，都在有限维分布意义收敛到它。零外场时 $\mu$ 在整体符号翻转下不变，而每个格点的磁化为零。

**证明。** 命题 4.6 已给出存在性。假设 $\mu,\nu$ 是两个态，固定观察集 $S$ 并把它放在一个大盒 $\Lambda_N$ 里。按照 (4.4)，两套关于 $S$ 的无条件概率分别是由各自盒外构型混合成的有限体积条件概率。从两态的盒外边缘分布中分别抽取一个边界，用 (5.5) 比这两个条件概率；由于上界对任意边界都成立，混合后仍有
$\|\mu_S-\nu_S\|_{\mathrm{TV}}\le\sum_{x\in S}\alpha^{\operatorname{dist}_1(x,\Lambda_N^c)}$。
令 $N\to\infty$，右侧为零，两态在所有有限坐标上相同，因而是同一个态。若固定任一方盒边界的序列，同样可将其观察集边缘与 $\mu$ 的盒外混合比较，得到同一个误差界，直接证明局部收敛。最后，零场局部规格在全翻转下不变，故翻转后的 $\mu$ 也是 Gibbs 态；唯一性说明它仍是 $\mu$，所以所有单点均值为零。证毕。

定理要求 $4\tanh K<1$，从逐邻居影响相加得到，是可算的充分条件，不是临界温度公式。低温的轮廓充分条件与这个高温条件之间留有空档，两章的证明没有确定空档里每一个温度的行为。

## 5.4　把另一个格点当作边界，得到相关衰减

**推论 5.4（两点协方差）。** 在定理 5.3 的范围内，若 $x\ne y$，则

$$
\bigl|\operatorname{Cov}_\mu(\sigma_x,\sigma_y)\bigr|
\le\alpha^{\|x-y\|_1}.
\tag{5.8}
$$

**证明。** 记 $p=\mu(\sigma_y=+1)$。由 (5.1) 和 (4.4)，$p$ 严格在零、一之间。写 $m_\pm=\mathbb E_\mu(\sigma_x\mid\sigma_y=\pm1)$。在同时包含 $x,y$ 的大盒 $\Lambda_N$ 里，将 $y$ 删去，把 $\Lambda_N\setminus\{y\}$ 当作内部。在两个条件事件下，盒外分布可以完全不同，而 $y$ 在外部并已固定。由 (4.4) 可把 $m_+,m_-$ 分别写成该删点区域的单点期望的混合。比较任意两套外部自旋时，分歧的外部点都位于 $\{y\}\cup\Lambda_N^c$，故由 (5.4)，

$$
|m_+-m_-|
\le 2\alpha^{\min\{\|x-y\|_1,\,\operatorname{dist}_1(x,\Lambda_N^c)\}} .
$$

因 $x,y$ 固定，取大盒使指数等于 $\|x-y\|_1$ 即可。再将协方差按 $\sigma_y$ 的两值展开：
$\operatorname{Cov}(\sigma_x,\sigma_y)=2p(1-p)(m_+-m_-)$。由于 $4p(1-p)\le1$，即得 (5.8)。证毕。

因此高温下，固定一个自旋给另一个造成的变化随距离被压下去。这和低温证明中不论盒多大仍能由边界选出相反磁化，是同一个模型里两种截然不同的极限行为。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（平方格里单邻居的精确最大影响）。** 在零外场的方格上，固定一个格点的其余三个邻居，只翻转第四个。证明对所有邻居图案，正值条件概率变动的最大值是 $\tfrac12\tanh(2K)$。若用这个更小的常数替换 (5.3) 中的 $\kappa$，唯一性的充分条件变成什么？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（只有一个外部格点不同）。** 在 $\Lambda_N$ 上比较两套边界，它们仅在 $y=(N+1,0)$ 不同，观察 $x=(0,0)$。用 (5.7) 证明
$$
d_x\le \kappa^{N+1}+\frac{\alpha^{N+3}}{1-\alpha^2}.
$$
为什么余项可以从长度 $N+3$ 开始数，而不是 $N+2$？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（两个轴向的耦合强度不同）。** 设水平键、竖直键的无量纲耦合分别为 $K_{\mathrm h},K_{\mathrm v}\ge0$，写 $\kappa_{\mathrm h}=\tanh K_{\mathrm h}$、$\kappa_{\mathrm v}=\tanh K_{\mathrm v}$。证明若 $\alpha_0=2\kappa_{\mathrm h}+2\kappa_{\mathrm v}<1$，则无限体积 Gibbs 态仍唯一。再设两个外部构型只在 $y_1\ge L_*$ 处可能不同，且存在 $\theta>0$ 使 $2\kappa_{\mathrm h}\cosh\theta+2\kappa_{\mathrm v}<1$，证明 $d_x\le e^{-\theta(L_*-x_1)}$。提示：用这个指数函数作 $d$ 的上界，从最大正差处反证。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（同一边界下的热浴链也会混合）。** 在定理 5.1 的范围内，用相同外部条件耦合两条热浴链。证明一次更新后分歧总数的条件期望，不超过更新前分歧总数的 $1-(1-\alpha)/|\Lambda|$ 倍。若其中一条从 Gibbs 态出发，给另一条从任意初值出发、更新 $m$ 次后的总变差上界。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（平均磁化的方差）。** 在唯一 Gibbs 态 $\mu$ 下，令 $\bar\sigma_\Lambda=|\Lambda|^{-1}\sum_{x\in\Lambda}\sigma_x$。用 (5.8) 证明
$$
\operatorname{Var}_\mu(\bar\sigma_\Lambda)
\le\frac{1+4\alpha/(1-\alpha)^2}{|\Lambda|},
$$
并推出它在 $|\Lambda|\to\infty$ 时依概率趋于零。这里的 $\Lambda$ 可以是任意有限非空格点集，无需重新在它外面加边界。

</div>

**延伸阅读。** [Dobrushin 关于 Gibbs 态唯一性的论文](https://www.mathnet.ru/php/archive.phtml?jrnid=faa&option_lang=eng&paperid=2795&wshow=paper)把类似的局部条件影响推广到更广泛的随机场；本章用实际的同步热浴更新构造比较耦合。
