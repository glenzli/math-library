# 第十章　球平均如何控制分数积分

在 $\mathbb R^3$ 中，一个有界物体的 Newton 势由距离倒数加权，把每一点的贡献加在一起。近处的核很大，但近处的质量可以用小球平均来控制；远处的核较小，质量却可能散得很远。这两个困难需要不同的估计。把分区半径选得刚好平衡，就能从第八章的极大函数思想，推导出高维分数积分的精确指数。下一章会讨论另一类不可绝对积分、必须利用正负抵消的核。

## 10.1 从区间到球，覆盖常数变了什么

写 $B(x,r)=\{y:|x-y|<r\}$，$\omega_d=|B(0,1)|$，这里 $d\ge1$。对 $f\in L^1_{\rm loc}(\mathbb R^d)$，定义以点为中心的球极大函数
$$
Mf(x)=\sup_{r>0}\frac{1}{\omega_d r^d}\int_{B(x,r)}|f(y)|\,dy.
$$
半径固定时球积分对中心连续：在一个紧中心邻域内，所有球都包含于同一有界集；球指示函数对几乎所有 $y$ 随中心收敛（球面零测），可用受控收敛。故 $\{Mf>\lambda\}$ 为开集，且 $M$ 次可加。

**命题 10.1（高维弱型与强型）。** 对 $f\in L^1(\mathbb R^d)$，
$$
|\{Mf>\lambda\}|\le \frac{3^d}{\lambda}\|f\|_1\qquad(\lambda>0).
$$
对 $1<p<\infty$ 与 $f\in L^p$，有 $\|Mf\|_p\le C_{d,p}\|f\|_p$。

**证明。** 对 $\{Mf>\lambda\}$ 中的任一紧子集，给每个点选一个平均超过 $\lambda$ 的中心球。取有限覆盖，按半径从大到小，每逢与已选球相交就跳过该球。原球族中的每个被跳过的球半径不超过某个与之相交的已选球，故整个被跳过的球包含在那个已选球的同心三倍球中。已选球 $B_\ell$ 两两不交，紧子集的测度至多 $\sum_\ell3^d|B_\ell|\le3^d\|f\|_1/\lambda$。取紧子集的上确界给弱型界。

对 $p>1$，在每个阈值 $\lambda$ 把 $f$ 拆成 $|f|>\lambda/2$ 与其补集的两部分。补集的极大值至多为 $\lambda/2$，第一部分属于 $L^1$，于是
$$
|\{Mf>\lambda\}|\le\frac{2\cdot 3^d}{\lambda}\int_{\{|f|>\lambda/2\}}|f|.
$$
以 $p\lambda^{p-1}$ 积分层集，Tonelli 给
$$
\|Mf\|_p^p
\le 2\cdot 3^d p\int |f(x)|\left(\int_0^{2|f(x)|}\lambda^{p-2}\,d\lambda\right)dx
=\frac{3^d\,2^p p}{p-1}\|f\|_p^p.
$$

**推论 10.2（球 Lebesgue 点）。** 对 $f\in L^1_{\rm loc}(\mathbb R^d)$，几乎处处有
$$
\lim_{r\downarrow0}\frac1{|B(x,r)|}\int_{B(x,r)}|f(y)-f(x)|\,dy=0.
$$

**证明。** 先设 $f\in L^1$。对连续紧支撑的 $g$，上式 $g$ 的振荡极限为零。$f$ 的极限上确界至多 $M(f-g)(x)+|f(x)-g(x)|$。故此振荡超过 $2\lambda$ 的测度，由弱型界和 Markov 界控制为 $(3^d+1)\|f-g\|_1/\lambda$。取 $C_c$ 函数在 $L^1$ 中逼近 $f$，再让正阈值遍历趋零的数列，即得所述结论。局部可积的情形在逐个增大的球内部截断，再取可数并；对内部点和足够小的半径，截断不改变局部平均。

## 10.2 平衡近处与远处

对 $0<\alpha<d$，定义未归一化的分数积分
$$
I_\alpha f(x)=\int_{\mathbb R^d}\frac{f(y)}{|x-y|^{d-\alpha}}\,dy,
$$
只在该积分绝对收敛的地方使用。我们先估计 $I_\alpha|f|$，所得上界也说明原式几乎处处有定义。正核在原点局部可积，但不是 $L^1$ 卷积核，故不能直接用第六章的可积核估计。

**定理 10.3（Hardy–Littlewood–Sobolev 强型与弱端点）。** 若 $1<p<d/\alpha$、$1/q=1/p-\alpha/d$，则 $\|I_\alpha f\|_q\le C_{d,\alpha,p}\|f\|_p$。若 $p=1$、$q_1=d/(d-\alpha)$，则
$$
|\{|I_\alpha f|>\lambda\}|\le C_{d,\alpha}\left(\frac{\|f\|_1}{\lambda}\right)^{q_1}
\qquad(\lambda>0),
$$
但一般不能将其换成强 $L^{q_1}$ 界。

**证明。** 固定半径 $R>0$。近区 $|x-y|\le R$ 用环壳 $2^{-j-1}R<|x-y|\le2^{-j}R$，$j\ge0$。将核上界 $(2^{-j-1}R)^{\alpha-d}$ 乘包住该环壳的球质量上界 $\omega_d(2^{-j}R)^d Mf(x)$，再对 $j$ 相加，得 $C_{d,\alpha}R^\alpha Mf(x)$。远区当 $1<p<d/\alpha$ 时，用 Hölder，写 $p'=p/(p-1)$：
$$
\int_{|x-y|>R}\frac{|f(y)|}{|x-y|^{d-\alpha}}\,dy
\le \|f\|_p\left(\int_{|z|>R}|z|^{-(d-\alpha)p'}\,dz\right)^{1/p'}
\le C_{d,\alpha,p}\|f\|_p R^{\alpha-d/p}.
$$
这里 $(d-\alpha)p'>d$ 恰是所列指数限制。对 $p=1$，远处直接用核的最大值，得到同一形式 $\|f\|_1R^{\alpha-d}$。

若 $f\ne0$，则 $Mf(x)>0$（某个足够大的球包含正质量）；由命题 10.1，它又几乎处处有限。取 $R=(\|f\|_p/Mf(x))^{p/d}$，两项平衡，给出
$$
I_\alpha|f|(x)\le C\|f\|_p^{\alpha p/d}\,(Mf(x))^{1-\alpha p/d}.
$$
$f=0$ 时结论直接成立。对 $p>1$，$(1-\alpha p/d)q=p$，故用强型极大界得到所需 $L^q$ 范数。对 $p=1$，由上式转成对 $Mf$ 的阈值，再用弱型界，得到层集估计；指数 $q_1$ 上 $\|f\|_1$ 的总次数为 $1+(\alpha/d)q_1=q_1$。

为见强端点失败，取单位球指示函数。对 $|x|\ge2$，球内所有 $y$ 满足 $|x-y|\le(3/2)|x|$，故其势至少为常数乘 $|x|^{\alpha-d}$。这个下界的 $q_1$ 次方在无穷远的径向积分是常数乘 $\int_2^\infty dr/r$，所以势不在 $L^{q_1}$。

这种按近远半径平衡的点态证明可参见 [Hedberg 的原论文](https://doi.org/10.2307/2039187)。这里没有得到最优常数，也没有处理临界 $p=d/\alpha$ 可能成立的其他空间估计。

**例 10.4（Newton 型势的指数）。** 在 $d=3$、$\alpha=2$ 时，核为 $|x|^{-1}$。若 $f\in L^{6/5}$，则 $1/q=5/6-2/3=1/6$，故势在 $L^6$。若总质量有限而密度只有 $L^1$ 控制，则本章保证弱 $L^3$，强 $L^3$ 不能仅从有限总质量推出。

指数不是任选的。令 $f_s(x)=f(sx)$、$s>0$，换元给 $I_\alpha f_s(x)=s^{-\alpha}I_\alpha f(sx)$。若在全尺度上都有无权的强型估计，且选取非零输入并使两边范数有限，则两边随 $s$ 的次数必相等，即 $\alpha+d/q=d/p$。尺度只规定指数的关系，不代替极大函数证明，也不区分强端点和弱端点。

## 习题

<div data-mb-exercise="ch10-ex01">

**习题 10.1。** 取 $d=3,\alpha=1,p=3/2$。求定理 10.3 给出的 $q$，并由换元算出 $\|I_1 f_s\|_q$ 和 $\|f_s\|_{3/2}$ 的尺度次数，核对二者相同。

</div>

<div data-mb-exercise="ch10-ex02">

**习题 10.2。** 令 $f=\mathbf1_{B(0,R)}$。求 $I_\alpha f(0)$，再对 $|x|\ge2R$ 给出与 $R^d |x|^{\alpha-d}$ 成正比的显式上、下界。

</div>

<div data-mb-exercise="ch10-ex03">

**习题 10.3。** 对上一题固定 $R=1$。利用远处下界证明 $I_\alpha f\notin L^q$ 对 $1\le q\le d/(d-\alpha)$ 均成立；区分临界和非临界的径向发散。

</div>

<div data-mb-exercise="ch10-ex04">

**习题 10.4。** 令 $p=d/\alpha>1$，$f_R(y)=|y|^{-\alpha}\mathbf1_{\{1<|y|<R\}}$（$R>2$）。比较 $\|f_R\|_p$ 与 $\inf_{|x|\le1/2}I_\alpha f_R(x)$，证明强 $L^{d/\alpha}\to L^\infty$ 界也不成立。

</div>

<div data-mb-exercise="ch10-ex05">

**习题 10.5。** 对 $d\ge2$、$1<p<d$、$f\in C_c^\infty(\mathbb R^d)$，沿从 $x$ 出发的每条射线积分 $\nabla f$，再作球面平均。证明 $\|f\|_{dp/(d-p)}\le C_{d,p}\|\nabla f\|_p$。

</div>
