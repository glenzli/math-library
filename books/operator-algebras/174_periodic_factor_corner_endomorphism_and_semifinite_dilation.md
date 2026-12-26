# 第一百七十四章　周期模因子的角自同构与半有限迹缩放扩张

前面已知非均匀二阶乘积因子的中心化子是超有限 II$_1$ 因子，而负模次数的部分等距会将初投影的迹缩小一个固定比例。本章利用中心化子投影的连续维数性质，把若干同次数部分等距拼成一个真正的等距算子，由它把中心化子同构到自身的适当角。随后反复扩张这一角同构：通过保持一致的缩放迹构造非保幺嵌入的直极限，再证明其 von Neumann 闭包为一个半有限 II$_\infty$ 因子，且原角同构扩张为该大因子上的迹缩放自同构。这样就把 III 型因子的局部模结构与半有限代数联系起来。

## 174.1　负次数等距的构造

沿用第 172–173 章的 III 型乘积因子 $M$、忠实正规状态 $\varphi$ 及其 II$_1$ 中心化子 $N=M_\varphi$，迹为 $\tau=\varphi|_N$。密度比为 $r=p/q>1$，设
$$
\lambda=r^{-1}=q/p\in(0,1).
$$
次数空间记为 $M_k$，满足 $M_kM_\ell\subset M_{k+\ell}$、$M_k^*=M_{-k}$，且对其中部分等距 $a$ 有中心化子支撑投影迹关系
$$
\tau(aa^*)=r^k\tau(a^*a).
$$

**定理 174.1（负一次数的等距）。** 存在 $v\in M_{-1}$，使
$$
v^*v=1,\qquad vv^*=e\in N,\qquad\tau(e)=\lambda.
\tag{174.1}
$$

**证明。** 取第一个局部位置的 $a=L_1(E_{21})\in M_{-1}$，则初投影 $f=a^*a$ 的迹为 $p$，终投影 $g=aa^*$ 的迹为 $q=\lambda p$，二者均在 $N$。

选正整数 $m$ 使 $1/m\le p$。因为 $N$ 为 II$_1$ 因子，其投影连续维数性质（第 57 章）保证存在 $f'\le f$、$\tau(f')=1/m$。令 $w=af'$，它仍在 $M_{-1}$，且为部分等距，初投影 $f'$，终投影 $g'=a f'a^*\in N$，由次数迹缩放得 $\tau(g')=\lambda/m$。

同样由 II$_1$ 投影连续维数，在 $N$ 中将单位分解为两两正交投影 $f_1,\ldots,f_m$，各迹 $1/m$。再取一个迹为 $\lambda$ 的投影，将其分成 $m$ 个两两正交投影 $g_1,\ldots,g_m$，各迹 $\lambda/m$。由有限因子中等迹投影的 Murray–von Neumann 等价性，选取 $s_i,t_i\in N$ 为部分等距，满足
$$
s_i^*s_i=f_i,\quad s_i s_i^*=f',\qquad
t_i^*t_i=g',\quad t_it_i^*=g_i.
$$
于是 $w_i=t_i w s_i\in M_{-1}$，它的初投影为 $f_i$、终投影为 $g_i$，直接利用这些恒等式可以逐项核对。由于这两组投影分别两两正交，$w_i^*w_j=w_iw_j^*=0$ 对 $i\ne j$ 成立。故有限和 $v=\sum_iw_i$ 仍在负一次数，且
$$
v^*v=\sum_i f_i=1,\qquad
vv^*=\sum_i g_i=e,\qquad\tau(e)=m(\lambda/m)=\lambda.
$$
证毕。

本章构造的 $v$ 是等距算子而不是酉元，因为 $\lambda<1$ 导致 $e\ne1$。它与正次数不可能存在等距算子的结论相容。

## 174.2　缩迹角同构及生成结构

由 (174.1) 定义正规星同态
$$
\beta:N\longrightarrow eNe,\qquad \beta(x)=vxv^*.
$$

**定理 174.2（角同构及生成）。** $\beta$ 是以 $e$ 为目标单位的正规星同构，满足
$$
\tau(\beta(x))=\lambda\tau(x)\quad(x\in N).
\tag{174.2}
$$
此外 $M=W^*(N,v)$，并且对整数 $k\ge1$，
$$
M_{-k}=Nv^k,\qquad M_k=v^{*k}N.
\tag{174.3}
$$

**证明。** 对 $x\in N=M_0$，次数相加得 $vxv^*\in M_0=N$，其左右乘以 $e$ 均不变。由 $v^*v=1$，$\beta$ 保乘法和伴随且单射。若 $y\in eNe$，则 $v^*yv$ 次数为零而在 $N$ 中，且 $v(v^*yv)v^*=eye=y$，故满射，逆也由有界乘法给出正规性。

对正元 $x\in N$，令 $a=vx^{1/2}\in M_{-1}$。由第 173 章的状态平方缩放，
$$
\varphi(aa^*)=\lambda\varphi(a^*a)=\lambda\tau(x).
$$
左侧为 $\tau(vxv^*)$，所以 (174.2) 成立；线性推广到一般元素。若 $a\in M_{-k}$，则 $av^{*k}\in N$，且 $a=(av^{*k})v^k$（$v^{*k}v^k=1$）；若 $a\in M_k$，则 $v^k a\in N$，且 $a=v^{*k}(v^ka)$。反向包含由次数加法立即得到。最后，模 Fourier 的有限和由第 173 章 Fejér 逼近强星稠密于 $M$，而各次数空间都落在 $W^*(N,v)$ 中，故等于全因子。证毕。

迭代角嵌入给 $\beta^k(N)=e_k N e_k$，其中 $e_k=v^k v^{*k}=\beta^k(1)$，且 $\tau(e_k)=\lambda^k$。这是因为 $\beta$ 的实现由等距 $v$ 共轭，连续迭代仍为从 $N$ 到相应角的同构。

## 174.3　非保幺直极限与规范迹

以下分析只使用一个 II$_1$ 因子 $(N,\tau)$ 及缩迹角同构 $\beta:N\to eNe$，$0<\lambda<1$，满足 (174.2)。建立代数直极限
$$
\mathcal A=\varinjlim(N\xrightarrow{\beta}N\xrightarrow{\beta}\cdots),
$$
其中每步嵌入都单射、等距、正规，但不保幺。记第 $n$ 个位置的嵌入为 $j_n:N\to\mathcal A$（$n\ge0$），于是
$$
j_n(x)=j_{n+1}(\beta(x)),\qquad
p_n=j_n(1),\qquad p_n\le p_{n+1}.
$$
在共同的足够晚位置比较元素，定义代数运算；由于所有嵌入都是单射星同态，代数运算及每个元素的算子范数良定义。

定义 $\mathcal A$ 上的有限取值正迹
$$
\mathrm{Tr}_0(j_n(x))=\lambda^{-n}\tau(x).
\tag{174.4}
$$
良定义性来自 $\lambda^{-(n+1)}\tau(\beta(x))=\lambda^{-n}\tau(x)$。在每个单层它是忠实有限迹，故在代数并上忠实且为迹。

取 $\mathcal A$ 的迹平方内积完备化 $K$。对 $x\in\mathcal A$，左乘 $L(x)$ 在各个包含 $x$ 的足够大位置上有 $\|L(x)y\|_2\le\|x\|\|y\|_2$；故延拓为 $K$ 上有界算子。表示忠实，因为若 $x=j_n(a)\ne0$，则 $x p_n=x\ne0$，并有正平方范数。又 $L(p_n)\uparrow I_K$ 强收敛，因为它最终固定每个代数并向量。以下识别 $\mathcal A$ 与其左乘表示，置
$$
B=W^*(\mathcal A)\subseteq B(K).
$$

**引理 174.3（有限角不增大）。** 对每个 $n$，有
$$
p_n B p_n=j_n(N).
\tag{174.5}
$$

**证明。** 对 $m\ge n$，$p_n=j_m(\beta^{m-n}(1))$。因 $\beta^{m-n}$ 将 $N$ 同构到以 $\beta^{m-n}(1)$ 为单位的角，
$$
p_n j_m(N)p_n=j_n(N).
$$
对于 $m<n$ 也显然包含于右侧。因此 $p_n\mathcal A p_n=j_n(N)$。要把这一等式推广到 $B$，只需确认 $j_n(N)$ 在 $K$ 的 $p_n$ 角表示是 von Neumann 闭的。其表示正规：对两个来自代数并的向量，取一个同时包含 $j_n(N)$ 及它们的足够大位置，矩阵系数由该层归一迹与固定因子乘法给出的正规泛函组成，并与迭代正规映射 $\beta^{m-n}$ 复合，故为正规。任意 Hilbert 向量可用代数并向量近似，矩阵系数在单位球上一致逼近这些正规泛函；正规泛函的范数闭性得到正规表示。该表示忠实，因而其像超弱闭。最后，$\mathcal A$ 在 $B$ 中强稠密（可加入单位，且 $p_n\uparrow I$ 使单位本已在强闭包），压缩是强连续，故 $p_n B p_n$ 落入强闭的 $j_n(N)$。反向包含显然。证毕。

## 174.4　半有限扩张及自同构

**定理 174.4（半有限 II$_\infty$ 扩张）。** $B$ 是 II$_\infty$ 因子，具有忠实正规半有限迹 $\mathrm{Tr}$，满足
$$
\mathrm{Tr}(X)=\sup_n \lambda^{-n}\tau(j_n^{-1}(p_n X p_n))\quad(X\in B_+).
\tag{174.6}
$$
其在 $\mathcal A_+$ 上恰为 $\mathrm{Tr}_0$。

**证明。** 由引理 174.3，右侧每项定义良好，并且随 $n$ 递增：在较晚有限角中，较早角的迹正是该角迹的限制，正元压缩的迹不大于原正元的迹。故该上确界定义正齐次、可加的权，正规性来自每个有限角迹的正规性及上确界交换。若 $X\in B_+$ 的值为零，则每个 $p_nXp_n=0$（有限角迹忠实），因 $p_n\to1$ 强收敛即 $X=0$，所以权忠实。在代数并的正元上，它等于相应角迹，故延拓 $\mathrm{Tr}_0$。

为证明是迹，对任意 $a\in B$，有
$$
\mathrm{Tr}(a^*a)=\sup_{m,n}\mathrm{Tr}_0(p_n a^*p_m a p_n).
$$
因为固定 $n$ 时，$p_n a^*p_m a p_n$ 随 $m$ 递增至 $p_n a^*a p_n$，由该有限角上的正规迹得到等式。同理
$$
\mathrm{Tr}(aa^*)=\sup_{m,n}\mathrm{Tr}_0(p_m a p_n a^*p_m).
$$
对固定 $m,n$，$p_m a p_n$ 属于 $p_\ell B p_\ell$（$\ell=\max(m,n)$），该角的规范有限迹满足通常迹性。因此两边相应有限迹值相等，取上确界得 $\mathrm{Tr}(a^*a)=\mathrm{Tr}(aa^*)$。

每个 $p_n$ 有有限迹 $\lambda^{-n}$。若 $X\in B_+$ 非零，存在 $n$ 使 $Y=X^{1/2}p_n X^{1/2}\ne0$，且 $0\le Y\le X$。利用迹性，
$$
\mathrm{Tr}(Y)=\mathrm{Tr}(p_n X p_n)\le\|X\|\lambda^{-n}<\infty.
$$
这证明半有限性。若 $z$ 在 $B$ 中心，则 $p_n z p_n$ 属于有限因子角 $p_n B p_n$ 的中心，故等于 $c_n p_n$。嵌套非零角的进一步压缩说明 $c_n$ 与 $n$ 无关；让 $p_n\uparrow1$ 得 $z$ 为标量，故 $B$ 为因子。又 $\mathrm{Tr}(1)=\sup_n\lambda^{-n}=\infty$，而其非零有限角 $p_0 B p_0\cong N$ 为 II$_1$ 型，不可能是 I 型因子的角。因此 $B$ 为 II$_\infty$ 型。证毕。

**定理 174.5（迹缩放自同构）。** 存在 $B$ 的正规星自同构 $\alpha$ 满足
$$
\alpha(j_n(x))=j_n(\beta(x)),\qquad
\mathrm{Tr}(\alpha(X))=\lambda\,\mathrm{Tr}(X)
\quad(X\in B_+).
\tag{174.7}
$$

**证明。** 先在代数并上定义首式。因嵌入等式 $j_n(x)=j_{n+1}(\beta(x))$，它与表示位置无关，逆为 $j_n(x)\mapsto j_{n+1}(x)$，所以是代数星自同构。在迹平方空间 $K$ 上定义
$$
W(j_n(x))=\lambda^{-1/2}j_n(\beta(x)).
$$
由 (174.4) 及迹缩放，$\|W(j_n(x))\|_2^2=\|j_n(x)\|_2^2$，且原代数并上满射，因此延拓为酉元。由左乘运算，$WL(a)W^*=L(\alpha(a))$；固定酉共轭将强生成的代数 $B$ 映回自身，给正规自同构延拓。

对 $n\ge0$ 有 $\alpha(p_{n+1})=p_n$，而在每个有限角上迹缩放已由代数式 (174.4) 得出。故
$$
\begin{aligned}
\mathrm{Tr}(\alpha(X))
&=\sup_n \mathrm{Tr}(p_n\alpha(X)p_n)\\
&=\sup_n\mathrm{Tr}(\alpha(p_{n+1}Xp_{n+1}))
=\lambda\sup_n\mathrm{Tr}(p_{n+1}Xp_{n+1})\\
&=\lambda\,\mathrm{Tr}(X).
\end{aligned}
$$
这里有限角迹与总迹相容，故包括 $+\infty$ 的情形也成立。证毕。

原角同构因此被扩充为一个全代数自同构。下一章将用这一迹缩放半有限因子及离散交叉积重新构造原周期 III 型因子。

## 习题

[查看本章题解](SOLUTIONS.md#第一百七十四章)

<div data-mb-exercise="ch174-ex01">

**练习 174.1（负次数部分等距的拼接）。** 在定理 174.1 的构造中，逐项证明 $w_i=t_iws_i$ 的初投影、终投影分别为 $f_i,g_i$，并直接说明异项正交。

</div>

<div data-mb-exercise="ch174-ex02">

**练习 174.2（迭代角）。** 若 $v$ 是 (174.1) 中的等距，令 $e_k=v^kv^{*k}$。证明 $e_{k+1}\le e_k$、$\tau(e_k)=\lambda^k$ 及 $\bigwedge_k e_k=0$。

</div>

<div data-mb-exercise="ch174-ex03">

**练习 174.3（直极限迹相容）。** 证明式 (174.4) 与两种不同的代表 $j_n(x)=j_m(y)$ 相容，并计算各 $p_n$ 及 $p_{n+1}-p_n$ 的迹。

</div>

<div data-mb-exercise="ch174-ex04">

**练习 174.4（迹缩放酉实施）。** 在迹平方空间上，核对 $W^{-1}(j_n(x))=\sqrt\lambda\,j_{n+1}(x)$，并证明它确实与定理 174.5 的 $W$ 互逆。

</div>

<div data-mb-exercise="ch174-ex05">

**练习 174.5（有限角投影的比较）。** 对构造出的 II$_\infty$ 因子 $B$，证明 $p_{n+1}$ 与 $p_n$ 不 Murray–von Neumann 等价；另一方面证明 $\alpha$ 将 $p_{n+1}$ 映为 $p_n$，说明自同构并不必须保持给定半有限迹。

</div>
