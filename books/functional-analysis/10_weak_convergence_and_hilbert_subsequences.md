# 第十章　弱收敛与 Hilbert 空间的弱收敛子列

在 $\ell^2$ 中，令 $e_n$ 只在第 $n$ 个坐标等于 $1$，其余坐标为 $0$。任意一个固定坐标最终都读到 $0$，但 $\|e_n\|_2$ 一直等于 $1$。输入没有按范数接近零，只是非零项移到了越来越远的位置。进一步问：即便允许用任意连续线性泛函测量，能不能用同一个泛函一直检测到这项偏差？

这个问题有一个反面的用处。若只知道近似解的范数有统一上界，通常抽不出按范数收敛的子列；但在 Hilbert 空间里，可以抽出一列使所有固定的连续线性测量同时收敛。取极限后，哪些约束仍然成立，哪些量只剩一个不等式？这决定了弱收敛能否用于找解。

## 10.1 固定每一个连续线性泛函

设 $\mathbb F$ 是 $\mathbb R$ 或 $\mathbb C$，$X$ 是 $\mathbb F$ 上的赋范空间。沿用[第三章](03_linear_functionals_and_dual_spaces.md)的记号，$X^*$ 是 $X$ 的有界 $\mathbb F$-线性泛函所成的对偶空间。

**定义 10.1（弱收敛）。** 对 $X$ 中的序列 $(x_n)$ 和 $x\in X$，若对每个固定的 $f\in X^*$ 都有 $f(x_n)\to f(x)$，称 $(x_n)$ **弱收敛**到 $x$，记为 $x_n\rightharpoonup x$。为和它区分，有时把范数收敛称为**强收敛**。

强收敛推出弱收敛，因为 $|f(x_n)-f(x)|\le\|f\|\|x_n-x\|$。两者的差别在于能否对所有 $\|f\|\le1$ 同时控制误差。下面的范数公式说明，统一控制这样的误差恰好就是范数收敛。

**引理 10.2（用有界泛函测范数）。** 对任意实或复赋范空间 $X$ 及 $z\in X$，
$$
\|z\|=\max_{\substack{f\in X^*\\ \|f\|\le1}}|f(z)|.
$$

**证明。** 对任意 $\|f\|\le1$，有 $|f(z)|\le\|z\|$。若 $z=0$，零泛函就取到等号。实空间的非零情形见[第四章练习 4.3](SOLUTIONS.md#第四章)。

若 $X$ 是复空间，先把 $X$ 看成范数不变的实赋范空间。用实情形取实线性泛函 $g$，使得 $|g(w)|\le\|w\|$ 对所有 $w\in X$ 成立，且 $g(z)=\|z\|$。令 $f(w)=g(w)-i g(iw)$。这个 $f$ 实线性，且 $f(iw)=i f(w)$，所以它是复线性的。若 $f(w)\ne0$，取模为 $1$ 的复数 $\alpha$ 使 $\alpha f(w)=|f(w)|$，于是
$$
|f(w)|=\operatorname{Re} f(\alpha w)=g(\alpha w)\le\|\alpha w\|=\|w\|.
$$
若 $f(w)=0$，不等式同样成立。因此 $\|f\|\le1$；而 $\operatorname{Re} f(z)=g(z)=\|z\|$，故这个 $f$ 取到等号。

**命题 10.3（弱极限与一致估计）。** 设 $x_n\rightharpoonup x$ 在赋范空间 $X$ 中成立，则弱极限唯一，并且
$$
\sup_n\|x_n\|<\infty,\qquad
\|x\|\le\liminf_{n\to\infty}\|x_n\|.
\tag{10.1}
$$
若 $Y$ 是同一标量域上的赋范空间且 $T:X\to Y$ 为有界线性算子，则 $Tx_n\rightharpoonup Tx$。

**证明。** 若 $x$、$y$ 都是弱极限，任意 $f\in X^*$ 给出 $f(x-y)=0$，故引理 10.2 给出 $\|x-y\|=0$。选取 $\|f\|\le1$ 使 $|f(x)|=\|x\|$，则 $|f(x_n)|\to\|x\|$ 且 $|f(x_n)|\le\|x_n\|$，给出 (10.1) 的第二式。这通常称为范数的弱序列下半连续性。

为证第一式，对每个 $n$ 定义 $E_n:X^*\to\mathbb F$，$E_n(f)=f(x_n)$。$E_n$ 线性，且 $|E_n(f)|\le\|x_n\|\|f\|$，由引理 10.2 有 $\|E_n\|=\|x_n\|$。弱收敛保证对每个 $f$，标量列 $(E_n(f))$ 收敛，因而有界。[第三章](03_linear_functionals_and_dual_spaces.md)证明了 $X^*$ 完备，即使 $X$ 本身不完备；故[第七章的一致有界原理](07_baire_category_and_uniform_boundedness.md)可用在定义域 $X^*$ 上，得到 $\sup_n\|E_n\|<\infty$。

最后，对任意 $g\in Y^*$，$g\circ T$ 是 $X$ 上的有界线性泛函，因为 $|g(Tu)|\le\|g\|\|T\|\|u\|$。将弱收敛用在这个泛函上，就有 $g(Tx_n)\to g(Tx)$。

## 10.2 Hilbert 空间里哪些量看得见

设 $H$ 是 $\mathbb F$ 上的 Hilbert 空间，内积对第一变量线性、对第二变量共轭线性。由[第六章的 Riesz 表示定理](06_riesz_representation_for_hilbert_spaces.md)，$H^*$ 的元素恰为 $v\mapsto\langle v,h\rangle$，其中 $h$ 遍历 $H$。因此有判据
$$
x_n\rightharpoonup x
\quad\Longleftrightarrow\quad
\text{对所有 } h\in H,\ \langle x_n,h\rangle\longrightarrow\langle x,h\rangle .
\tag{10.2}
$$

**例题 10.4（移走的坐标）。** 在 $\ell^2(\mathbb F)$ 中，$e_n\rightharpoonup0$，却不按范数收敛到零。

**解。** 对固定的 $h=(h_j)_{j\ge1}\in\ell^2(\mathbb F)$，由于 $\sum_{j\ge1}|h_j|^2<\infty$，有 $h_n\to0$，故 $\langle e_n,h\rangle=\overline{h_n}\to0$。由 (10.2) 得弱收敛。但 $\|e_n\|_2=1$。这里为 $\|e_n\|_2$ 取到等号的测试向量是 $e_n$ 自己；它随 $n$ 改变，不是弱收敛定义中的固定向量。

在弱极限中，范数可以变小。如果范数恰好没有损失，就能用内积把距离算回来。

**命题 10.5（范数收敛的补充条件）。** 若 $x_n\rightharpoonup x$ 在 Hilbert 空间 $H$ 中成立，那么 $x_n\to x$ 按范数成立，当且仅当 $\|x_n\|\to\|x\|$。

**证明。** 必要性由 $|\|x_n\|-\|x\||\le\|x_n-x\|$ 得出。反过来，由 (10.2) 对 $h=x$ 使用弱收敛，再展开
$$
\|x_n-x\|^2=\|x_n\|^2-2\operatorname{Re}\langle x_n,x\rangle+\|x\|^2 .
$$
右侧趋向 $\|x\|^2-2\|x\|^2+\|x\|^2=0$。这个反向论证依赖内积；练习 10.4 给出一般 Banach 空间中的反例。

## 10.3 怎样抽出一条对所有测试向量收敛的子列

为一个固定的 $h$ 抽取标量收敛子列并不难。困难是不同 $h$ 可能要求不同的子列，且 $H$ 中的测试向量远不止可数多个。下面把可数化放在序列实际经过的闭子空间中，不对整个 $H$ 加可分性假设。

**定理 10.6（Hilbert 空间的有界序列有弱收敛子列）。** 设 $H$ 是实或复 Hilbert 空间，$(x_n)$ 是 $H$ 中任意序列。若存在 $R<\infty$ 使 $\|x_n\|\le R$ 对所有 $n$ 成立，则存在严格递增的 $(n_k)$ 和 $x\in\overline{\operatorname{span}}\{x_n:n\ge1\}$，使 $x_{n_k}\rightharpoonup x$ 且 $\|x\|\le R$。

**证明。** 令 $M=\overline{\operatorname{span}}\{x_n:n\ge1\}$，闭包在 $H$ 的范数下取。它是闭线性子空间，因此在继承的内积下是 Hilbert 空间。对有限个 $x_n$ 取有理系数的线性组合（复空间取实部、虚部均为有理数的系数），得到 $M$ 的可数稠密集。稠密性来自：每个有限线性组合都可逐个逼近系数，三角不等式控制对应向量的误差，而有限线性组合在 $M$ 中稠密。把这个集列为 $(d_j)_{j\ge1}$，若元素有限就允许重复。

对每个 $j$，$\langle d_j,x_n\rangle$ 的绝对值不超过 $R\|d_j\|$。先对 $j=1$ 抽取使这个标量列收敛的无限子列，再在该子列中对 $j=2$ 抽取，如此继续。这使用实数或复数中的有界序列有收敛子列。记第 $j$ 次留下的递增指标列为 $S_j$，故 $S_{j+1}$ 是 $S_j$ 的子列。取 $n_k$ 为 $S_k$ 的第 $k$ 项。$S_{k+1}$ 的第 $k+1$ 项至少为 $S_k$ 的第 $k+1$ 项，故 $n_{k+1}>n_k$。固定 $j$ 后，$k\ge j$ 的 $n_k$ 都属于 $S_j$，所以这一条对角子列使每个 $\langle d_j,x_{n_k}\rangle$ 收敛。

现在固定任意 $v\in M$。由 Cauchy–Schwarz，对于所有 $k,l,j$，
$$
|\langle v,x_{n_k}\rangle-\langle v,x_{n_l}\rangle|
\le 2R\|v-d_j\|
  +|\langle d_j,x_{n_k}\rangle-\langle d_j,x_{n_l}\rangle|.
$$
给定 $\varepsilon>0$，先选 $d_j$ 使 $\|v-d_j\|<\varepsilon/(2(1+2R))$；再取 $k,l$ 足够大，使第二项小于 $\varepsilon/2$。于是 $\langle v,x_{n_k}\rangle$ 是 Cauchy 列，有标量极限。令 $L(v)=\lim_k\langle v,x_{n_k}\rangle$。由于对第一变量取了极限，$L$ 是 $\mathbb F$-线性泛函，并且 $|L(v)|\le R\|v\|$。由第六章的 Riesz 表示定理，存在 $x\in M$ 使 $L(v)=\langle v,x\rangle$ 对所有 $v\in M$ 成立，且 $\|x\|=\|L\|\le R$。

最后，任取 $h\in H$。用[第五章的正交分解](05_hilbert_space_and_orthogonal_projections.md)（复情形见[第六章](06_riesz_representation_for_hilbert_spaces.md)），写作 $h=P_Mh+r$，其中 $P_Mh\in M$ 且 $r\perp M$。因为 $x$ 和 $x_{n_k}$ 都在 $M$ 中，$r$ 与它们的内积均为零。因此
$$
\langle h,x_{n_k}\rangle=\langle P_Mh,x_{n_k}\rangle
  \longrightarrow \langle P_Mh,x\rangle=\langle h,x\rangle .
$$
取共轭便得到 (10.2)，所以 $x_{n_k}\rightharpoonup x$ 在整个 $H$ 中成立。

这里有两个不同的步骤：有界性让标量极限从可数稠密集延伸到所有测试向量，Riesz 表示让这些读数对应到原空间中的一个向量。只知道各坐标的极限并不能代替这两步。定理 10.6 是关于**序列**的结论；练习 10.3 表明一般 Banach 空间的有界序列不必有弱收敛子列。

## 10.4 用弱极限取得能量的最小值

设 $C\subset H$ 包含每个取值于 $C$ 的弱收敛序列的极限，就称 $C$ **弱序列闭**。例如，任意多个形如 $f(u)=c$ 或者 $\operatorname{Re}f(u)\ge c'$ 的条件（$f\in H^*$，$c\in\mathbb F$，$c'\in\mathbb R$）可以共同定义一个弱序列闭集：对任意固定的条件，可以在标量域中取极限，因而每个条件仍成立。不必对各条件同时得到统一的收敛速度。

**定理 10.7（带约束的二次能量）。** 设 $H,K$ 是同一标量域上的 Hilbert 空间，$T:H\to K$ 为有界线性算子，$b\in K$，$\lambda>0$，且 $C\subset H$ 非空并且弱序列闭。则
$$
J(u)=\|Tu-b\|_K^2+\lambda\|u\|_H^2
$$
在 $C$ 上取得最小值。若 $C$ 还是凸集，最小点唯一。

**证明。** 记 $m=\inf_{u\in C}J(u)$。由于 $C$ 非空且 $J$ 取有限非负值，$m$ 有限，且可以选 $u_n\in C$ 使 $m\le J(u_n)\le m+1/n$。由 $\lambda\|u_n\|_H^2\le J(u_n)$，序列有界。定理 10.6 给出弱收敛子列 $u_{n_k}\rightharpoonup u$，而 $C$ 的弱序列闭性保证 $u\in C$。

由命题 10.3 以及线性泛函对固定平移的作用，$Tu_{n_k}-b\rightharpoonup Tu-b$。将 (10.1) 分别用于 $u_{n_k}$ 与 $Tu_{n_k}-b$，再对非负范数平方，有
$$
J(u)\le \liminf_k \|Tu_{n_k}-b\|_K^2
        +\lambda\liminf_k \|u_{n_k}\|_H^2
     \le \liminf_k J(u_{n_k})=m.
$$
最后一个不等式来自下极限的性质：给定任意正容差，充分靠后的两项各自不小于其下极限减该容差。因为 $u\in C$，反向有 $m\le J(u)$。

若 $u,v\in C$ 都取到 $m$，且 $C$ 凸，$w=(u+v)/2$ 仍在 $C$。对 $Tu-b,Tv-b$ 和 $u,v$ 分别展开内积，得
$$
J(w)=\tfrac12 J(u)+\tfrac12 J(v)
      -\tfrac14\|T(u-v)\|_K^2-\tfrac{\lambda}{4}\|u-v\|_H^2 .
$$
若 $u\ne v$，则 $J(w)<m$，与下确界矛盾，故 $u=v$。

**例题 10.8（误差可趋于零却没有最小点）。** 在 $H=K=C=\ell^2(\mathbb F)$ 中，设 $(Tu)_j=u_j/j$，$b_j=1/j$。只用拟合项 $\|Tu-b\|_2^2$ 时，下确界为零但无法取到；加上 $\lambda\|u\|_2^2$（$\lambda>0$）后，唯一最小点是 $u_j=(1+\lambda j^2)^{-1}$。

**解。** $\|Tu\|_2\le\|u\|_2$，所以 $T$ 有界；$b$ 属于 $\ell^2(\mathbb F)$。取 $u^{(N)}$ 的前 $N$ 个坐标为 $1$、其余为 $0$，则
$$
\|Tu^{(N)}-b\|_2^2=\sum_{j>N}j^{-2}\longrightarrow0 .
$$
可若 $Tu=b$，则每个 $u_j=1$，这样的数列不在 $\ell^2$ 中。注意 $\|u^{(N)}\|_2=\sqrt N$，这列逼近解无统一范数上界。

对于 $\lambda>0$，第 $j$ 个坐标在能量中的贡献是 $j^{-2}|u_j-1|^2+\lambda|u_j|^2$，可配方成
$$
(j^{-2}+\lambda)\left|u_j-\frac{1}{1+\lambda j^2}\right|^2
+\frac{\lambda}{1+\lambda j^2}.
$$
因此每一项都在所给坐标上取到最小。由 $(1+\lambda j^2)^{-1}\le 1/(\lambda j^2)$，这些坐标组成的序列属于 $\ell^2$，故它同时实现各坐标的最小值，求和后得到所述唯一最小点。

这样的存在性证明不用先猜最小点。它需要有界的极小序列、能保留约束的收敛方式，以及取极限时不抬高能量的不等式。在更一般的 Banach 空间里，怎样保证第二步真的给出原空间中的极限，是研究反射性的起点。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1（坐标极限与共同上界）。** 设 $x^{(n)}\in\ell^2(\mathbb F)$，$\sup_n\|x^{(n)}\|_2\le R<\infty$。若对每个 $j$ 有 $x_j^{(n)}\to a_j$，证明 $a\in\ell^2(\mathbb F)$、$\|a\|_2\le R$，且 $x^{(n)}\rightharpoonup a$。再给出一个固定的测试向量，证明 $(n e_n)$ 虽逐坐标趋于零，却没有弱收敛子列。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2（削弱高坐标）。** 设标量列 $(s_j)_{j\ge1}$ 有界，并令 $D:\ell^2(\mathbb F)\to\ell^2(\mathbb F)$，$(Du)_j=s_j u_j$。证明：$D$ 把每个弱趋于零的序列映成范数趋于零的序列，当且仅当 $s_j\to0$。要求从有限坐标与余项的估计出发，不调用紧算子定理。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3（换一个范数，有界序列可能抽不出弱收敛子列）。** 令 $\ell^1(\mathbb F)$ 由绝对可和的 $\mathbb F$-数列组成，取范数 $\|u\|_1=\sum_j|u_j|$。证明这是 Banach 空间，其中标准坐标向量序列 $(e_n)$ 有界，但没有弱收敛子列。提示：除坐标泛函外，考虑所有坐标之和。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4（范数保留仍然不够）。** 设 $c_0(\mathbb F)$ 为趋于零的数列组成的空间，取范数 $\|u\|_\infty=\sup_j|u_j|$。先证明它完备。对任意 $f\in c_0(\mathbb F)^*$，证明 $\sum_j|f(e_j)|\le\|f\|$；不必先识别整个对偶。再在该空间中给出满足 $x_n\rightharpoonup x$、$\|x_n\|_\infty\to\|x\|_\infty$ 但不按范数收敛的例子。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5（凸约束中，差一点最小意味着离解不远）。** 在定理 10.7 的凸集情形中，记 $u_*$ 为唯一最小点。证明对每个 $u\in C$，
$$
J(u)-J(u_*)\ge\|T(u-u_*)\|_K^2+\lambda\|u-u_*\|_H^2 .
$$
由此证明任何满足 $J(u_n)\to J(u_*)$ 的可行序列 $(u_n)$ 都按范数收敛到 $u_*$。提示：把最小性用在 $(1-t)u_*+tu$，令 $t$ 从右趋向零。

</div>
