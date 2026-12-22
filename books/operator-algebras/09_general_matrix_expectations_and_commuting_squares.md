# 第九章　一般矩阵条件期望与交换方

第四章的条件期望留下整片对角块。若子代数无法用这种分块直接描述，是否还有一个保迹的「最近点」？即使各自都有，先保留一种观测量再保留另一种，也未必等于只保留二者共同承认的观测量。本章将前一个问题交给迹内积，再把后一个问题化成可量化的投影次序。

## 9.1　任一含幺星子代数都有唯一保迹条件期望

记 $\tau_n(X)=\operatorname{Tr}(X)/n$，对 $M_n=M_n(\mathbb C)$ 用内积 $\langle X,Y\rangle_2=\tau_n(X^*Y)$；按第四章的约定，内积对第二变量线性。把归一化迹换成普通迹不会改变正交投影。设 $\mathcal B\subseteq M_n$ 是含 $I$ 的星子代数，记 $E_{\mathcal B}$ 为到 $\mathcal B$ 的正交投影。

**定理 9.1（一般的矩阵条件期望）。** $E_{\mathcal B}$ 既保迹、保单位和伴随，又有双模性
$$
E_{\mathcal B}(BX C)=B\,E_{\mathcal B}(X)\,C
\qquad (B,C\in\mathcal B).
$$
它完全正，且是第四章定义 4.6 中到 $\mathcal B$ 的唯一保迹条件期望。

**证明。** 投影固定 $I$，以 $I$ 和 $X-E_{\mathcal B}X$ 配对给保迹。若 $Y=X-E_{\mathcal B}X$ 与 $\mathcal B$ 正交，则对 $D\in\mathcal B$，
$\tau_n(D^*Y^*)=\overline{\tau_n(YD)}=0$，利用了迹的循环性和 $\mathcal B$ 对伴随封闭。故 $Y^*$ 仍与 $\mathcal B$ 正交，投影保伴随。对 $B,C,D\in\mathcal B$ 又有
$$
\tau_n(D^* B Y C)=\tau_n(C D^* B Y)=0
$$
因为 $C D^* B$ 在子代数中。因此原残差 $Y$ 左右乘上子代数元后仍是残差，留下的恰是 $B\,E_{\mathcal B}(X)\,C$，得到双模性。

设 $X\ge0$、$Z=E_{\mathcal B}(X)$。$Z$ 自伴；如果它有负谱，取到全部负特征空间的非零谱投影 $P$。$P$ 是 $Z$ 的多项式（在有限谱上插值），所以在 $\mathcal B$ 中。此时
$$
0>\tau_n(PZ)=\tau_n(PX)=\tau_n(PXP)\ge0,
$$
矛盾。故投影为正。对每个 $k$，逐块作用的 $E_{\mathcal B}^{(k)}$ 正是 $M_k(M_n)$ 到其含幺星子代数 $M_k(\mathcal B)$ 的迹正交投影：矩阵单位方向互相正交，逐块正交条件恰好给整体正交。因此刚证明的正性在每一阶成立，得到完全正性。

最后，若 $F$ 为另一个保迹条件期望，对 $D\in\mathcal B$ 用双模性及保迹得到 $\tau_n(D^*F(X))=\tau_n(F(D^*X))=\tau_n(D^*X)$。故 $F(X)$ 满足唯一的正交投影条件，$F=E_{\mathcal B}$。$\square$

例如 $\mathcal B$ 由一组两两正交、和为 $I$ 的非零投影 $P_1,\ldots,P_s$ 线性张成时，
$$
E_{\mathcal B}(X)=\sum_j\frac{\operatorname{Tr}(P_jX)}{\operatorname{rank}P_j}P_j.
\tag{9.2}
$$
这来自 $P_j$ 的迹正交性。它不仅删掉跨块项，还将每块内部平均为一个标量；因此与第四章留下完整块的压缩不是同一个操作。保留哪类观测量，决定了应投向哪个子代数。

## 9.2　两次投影何时等于一次共同投影

给两个含幺星子代数 $\mathcal B,\mathcal C$，它们的交 $\mathcal D=\mathcal B\cap\mathcal C$ 仍是这样的子代数。写 $P=E_{\mathcal B}$、$Q=E_{\mathcal C}$、$R=E_{\mathcal D}$，都看作迹内积空间上的正交投影。

**命题 9.2（交换方）。** $PQ=QP$ 当且仅当 $PQ=R$。因此，按任一次序各保留一遍恰好得到共同子代数上的条件期望，当且仅当两个投影交换；这种情形称为交换方。

**证明。** 若 $P,Q$ 交换，$PQ$ 自伴且幂等。它的像落在两者像的交内，而且在交内逐点为恒等，故它是到交的正交投影 $R$。反过来若 $PQ=R$，取伴随得到 $QP=R$。$\square$

**例 9.3（两种完全不同的对角眼光也可交换）。** 设 $\mathcal B$ 是标准基中的对角代数，$\mathcal C$ 是另一组正交归一基 $(f_j)$ 中的对角代数，且 $|\langle e_i,f_j\rangle|^2=1/n$。若 $X\in\mathcal B$，则 $f_j^*X f_j=\tau_n(X)$ 对所有 $j$ 成立，故 $E_{\mathcal C}(X)=\tau_n(X)I$。于是 $QP(X)=\tau_n(X)I$ 对任意 $X$ 成立；该标量投影自伴，故 $PQ=QP$，且交只有标量矩阵。这里不能把基之间的变换理解为重排了标准对角块；交换性来自各坐标权重完全相等。

## 9.3　不交换时，反复交替仍能到达交

**定理 9.4（交替条件期望）。** 在上述记号下，设 $S=QPQ$，并记 $\lambda$ 为 $S$ 在 $\operatorname{ran}(R)^\perp$ 上最大的特征值；若这个正交补为空，约定 $\lambda=0$。则 $0\le\lambda<1$，而且对 $m\ge2$，
$$
\|(PQ)^m-R\|_{2\to 2}\le\lambda^{m-1}.
\tag{9.3}
$$
所以反复交替总在迹二范数中收敛到共同投影；$\lambda$ 是有限维的收敛率信息，不需要猜测两次期待是否已相同。

**证明。** $S$ 自伴且 $0\le S\le I$，因为
$$
\langle X,SX\rangle_2=\|P Q X\|_2^2\le\|Q X\|_2^2\le\|X\|_2^2 .
$$
若 $SX=X$，两个不等式都取等，正交投影取等迫使 $QX=X$ 和 $PQX=QX$，故 $X$ 在共同像中。反过来，共同像上的每个向量都被 $S$ 固定。因此 $1$ 的特征空间恰为 $\operatorname{ran}R$；有限维谱定理给 $\|S^{m-1}-R\|_{2\to2}=\lambda^{m-1}$。而 $(PQ)^m=P S^{m-1}Q$，且 $PRQ=R$。两侧的 $P,Q$ 为收缩投影，给出 (9.3)。$\square$

例如在 $M_2$ 中取 $Z=\operatorname{diag}(1,-1)$、$X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，令 $\mathcal B=\operatorname{span}(I,Z)$、$\mathcal C=\operatorname{span}(I,H)$，$H=\cos\theta\,Z+\sin\theta\,X$。$H^2=I$，所以两个都是星子代数。若 $0<\theta<\pi/2$，除标量方向外，它们是两条不同、非正交的迹正交线。此时 $S$ 在 $H$ 方向上的特征值是 $\cos^2\theta$，在其他非共同方向上为零；当两线很接近时，两个投影各自都很简单，但交替收敛仍可能很慢。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在 $M_3$ 取 $P=\operatorname{diag}(1,1,0)$，$\mathcal B=\operatorname{span}_{\mathbb C}(I,P)$。对矩阵 $\begin{pmatrix}1&2&0\\2&5&3\\0&3&4\end{pmatrix}$ 求 $E_{\mathcal B}$，再与保留 $2,1$ 对角块的压缩比较。指出两者改变了哪些不同的信息。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设 $\mathcal B\subseteq\mathcal C$ 都是含幺星子代数，证明 $E_{\mathcal B}E_{\mathcal C}=E_{\mathcal C}E_{\mathcal B}=E_{\mathcal B}$。在 $M_5$ 中，取 $\mathcal C=M_2\oplus M_3$ 的块对角代数，$\mathcal B=\{\lambda I_2\oplus\mu I_3\}$。一个矩阵的两块对角迹分别为 $4,3$，求它投到 $\mathcal B$ 及全体标量矩阵的结果。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 令 $F=(n^{-1/2}\omega^{ab})_{0\le a,b<n}$，$\omega=e^{2\pi i/n}$。标准对角代数 $\mathcal B$ 与 $F\mathcal B F^*$ 的条件期望是否交换？证明 $F$ 酉，求交代数与投影复合。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对第 9.3 节末的 $\mathcal B,\mathcal C$，求任意矩阵 $A$ 的 $(E_{\mathcal B}E_{\mathcal C})^m(A)$ 公式（$m\ge1$），证明两个期待不交换并求每多做一轮的系数收缩率。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 在本章的有限维设定中，若对某个正整数 $m$ 已经有 $(PQ)^m=R$，证明其实 $PQ=R$。也就是说，不交换的情形不能在有限轮交替后对每个输入都恰好达到共同投影。

</div>
