# 第五章　复合系统与约化密度算符

设甲和乙各有一个二能级系统，每边都可以按 $0,1$ 两个标签读数。某种联合制备只给出 $(0,0)$ 和 $(1,1)$，概率各为一半。如果遮住乙的记录，甲看到的就是两个各半的概率。到这里，计算和给经典联合概率表求边缘没有区别。但甲还能换一组正交基来测量。对她来说，等权混合 $|0\rangle$ 与 $|1\rangle$，以及制备向量 $(|0\rangle+|1\rangle)/\sqrt2$，在原来的基下都给出各半的读数，换基后却可以区分。因此，只算出一张概率表还不够。我们要从联合状态中找出一个只作用在甲这一边的密度算符，让它能预测甲的每一种正交测量，而且不依赖用哪一组基来描述乙的系统。

## 5.1 只测一边，在联合空间中怎样写

把两个系统记为 $A$ 和 $B$。它们的状态空间 $\mathcal H_A,\mathcal H_B$ 都是非零有限维复内积空间，维数分别为 $m,n$。零维空间上只有零算符，迹为零，不能承载密度算符。内积对第一项共轭线性、对第二项线性，算符的伴随记作 $\dagger$。

**定义 5.1（复合空间与乘积算符）。** 取 $\mathcal H_A$ 和 $\mathcal H_B$ 的正交归一基 $(e_i)_{i=1}^m$、$(f_j)_{j=1}^n$。复合空间 $\mathcal H_{AB}=\mathcal H_A\otimes\mathcal H_B$ 取为以 $e_i\otimes f_j$ 为正交归一基的 $mn$ 维空间。若 $x=\sum_i x_i e_i$、$y=\sum_j y_j f_j$，定义乘积向量
$$
x\otimes y=\sum_{i,j}x_i y_j\,e_i\otimes f_j.
$$
对分别作用在 $\mathcal H_A,\mathcal H_B$ 上的线性算符 $S,U$，乘积算符 $S\otimes U$ 是由下式确定的联合空间上的线性算符：
$$
(S\otimes U)(x\otimes y)=Sx\otimes Uy.
$$
这条规则可先在乘积基上指定，再线性延拓；展开 $x,y$ 就得到它在任意乘积向量上的作用。

由坐标定义展开内积，有
$$
\langle x\otimes y,x'\otimes y'\rangle
=\langle x,x'\rangle\langle y,y'\rangle.
$$
因此，两边各换一组正交归一基，所得的 $mn$ 个乘积向量仍两两正交且范数为一，构成同一联合空间的一组基。乘积算符也有两条常用规则：复合时在两边各自相乘，取伴随时在两边各自取伴随。前一条可在每个乘积基向量上逐次作用得到；后一条来自上面的内积公式，因为 $\langle x,Sx'\rangle\langle y,Uy'\rangle=\langle S^\dagger x,x'\rangle\langle U^\dagger y,y'\rangle$，而乘积向量张成联合空间。

记两边的单位算符为 $I_A,I_B$。若 $P$ 是 $A$ 上的正交投影，那么只在 $A$ 上检查 $P$ 所对应的结果，在联合空间中用 $P\otimes I_B$。乘积算符的规则表明它仍自伴且平方等于自身。它筛选的是 $A$ 的方向，不筛选任何 $B$ 的方向。

具体地说，设联合单位向量为 $\psi=\sum_{i,j}c_{ij}e_i\otimes f_j$，而 $P_i$ 投影到 $e_i$ 所张成的直线。第一章的正交测量规则说：对单位向量 $\psi$ 和一个测量结果的正交投影 $Q$，该结果的概率是 $\|Q\psi\|^2$。因此
$$
\bigl\|(P_i\otimes I_B)\psi\bigr\|^2
=\left\|\sum_j c_{ij}e_i\otimes f_j\right\|^2
=\sum_j |c_{ij}|^2.
$$
这里相加的是概率，不是振幅。这一计算只针对给定的测量基，还没有定义一般的边缘状态。接下来要找的是一张矩阵：它的对角元能给出这组概率，换到别的测量基后也能给出正确的概率。

## 5.2 偏迹：沿未读的一边求和

以下用 $\operatorname{tr}$ 表示普通迹，记 $|u\rangle\langle v|$ 为把 $z$ 送到 $u\langle v,z\rangle$ 的算符。沿用第四章的密度算符定义与命题 4.4 的纯态判据：密度算符自伴、正半定且迹为一；其中秩一的恰为纯态，由某个单位向量 $\psi$ 的投影 $|\psi\rangle\langle\psi|$ 表示。以下要在新的联合空间中确立的是它的局部描述，不重证这一谱判据。

**定义 5.2（偏迹的求和公式）。** 设 $\mathcal H_A,\mathcal H_B$ 为非零有限维复内积空间，$T$ 是 $\mathcal H_{AB}$ 上任意线性算符。给定两边的正交归一基 $(e_i)$ 和 $(f_j)$，定义插入映射
$$
V_j:\mathcal H_A\longrightarrow\mathcal H_{AB},\quad V_jx=x\otimes f_j,
\qquad
W_i:\mathcal H_B\longrightarrow\mathcal H_{AB},\quad W_iy=e_i\otimes y.
$$
先分别在 $\mathcal H_A$ 与 $\mathcal H_B$ 上构造算符
$$
R_f(T)=\sum_j V_j^\dagger T V_j,\qquad
L_e(T)=\sum_i W_i^\dagger T W_i. \tag{5.1}
$$
命题 5.3 将证明这两个和不依赖用于求和的基。所得算符分别记作 $\operatorname{Tr}_B T$ 和 $\operatorname{Tr}_A T$，称为对 $B$ 和对 $A$ 的**偏迹**。下标指的是被去掉的一边。

以 $R_f(T)$ 为例，它的矩阵元是
$$
\langle e_i,R_f(T)e_k\rangle
=\sum_j\langle e_i\otimes f_j,T(e_k\otimes f_j)\rangle.
$$
左右两个 $A$ 标签 $i,k$ 可以不同，而每个加项的两个 $B$ 标签必须相同。若 $T=|\psi\rangle\langle\psi|$，把上一节的 $\psi$ 代入，右边就是 $\sum_j c_{ij}\overline{c_{kj}}$。取 $i=k$，得到刚才算出的概率；取 $i\ne k$，则得到换基时也会用到的非对角元。

**命题 5.3（迹刻画与基无关性）。** 设 $\mathcal H_A,\mathcal H_B$ 为非零有限维复内积空间，$T$ 为 $\mathcal H_{AB}$ 上任意线性算符。存在唯一一对算符 $R_A,R_B$，分别作用在 $\mathcal H_A,\mathcal H_B$ 上，使得对两边任意线性算符 $S,U$ 都有
$$
\begin{aligned}
\operatorname{tr}\bigl(T(S\otimes I_B)\bigr)&=\operatorname{tr}(R_A S),\\
\operatorname{tr}\bigl(T(I_A\otimes U)\bigr)&=\operatorname{tr}(R_B U).
\end{aligned} \tag{5.2}
$$
对任意正交归一基 $(e_i),(f_j)$，定义 5.2 中的 $R_f(T),L_e(T)$ 就是 $R_A,R_B$。因此两个偏迹都与求和所用的基无关。

**证明。** 普通迹可在任意正交归一基上按对角元求和：有限维中 $\operatorname{tr}(MN)=\operatorname{tr}(NM)$，所以幺正换基不改变迹。用定义 5.1 的乘积基和定义 5.2 的插入映射，有
$$
\begin{aligned}
\operatorname{tr}\bigl(T(S\otimes I_B)\bigr)
&=\sum_{i,j}\langle e_i\otimes f_j,T(Se_i\otimes f_j)\rangle\\
&=\sum_i\langle e_i,R_f(T)Se_i\rangle
=\operatorname{tr}\bigl(R_f(T)S\bigr).
\end{aligned}
$$
对第二式，联合空间上的对角和是 $\sum_{i,j}\langle e_i\otimes f_j,T(e_i\otimes Uf_j)\rangle$。先对 $i$ 求和，得到 $\sum_j\langle f_j,L_e(T)Uf_j\rangle=\operatorname{tr}(L_e(T)U)$。故两式都有解。

在任意有限维复内积空间上，若两个候选算符之差 $D$ 满足 $\operatorname{tr}(DM)=0$ 对所有线性算符 $M$ 成立，取 $M=D^\dagger$。对任一正交归一基 $(h_k)$，有
$$
0=\operatorname{tr}(DD^\dagger)=\sum_k\|D^\dagger h_k\|^2.
$$
于是 $D^\dagger$ 在每个基向量上都为零，故 $D=0$。这分别证明了 $R_A$ 与 $R_B$ 的唯一性。由于任意基算出的候选都满足同一组迹等式，改变求和用的基不会改变算符。$\square$

基无关并不是说 $\operatorname{Tr}_B T$ 在不同的 $A$ 基里有相同的矩阵元。它说的是：即使在计算时换掉整组 $B$ 基，最终得到的 $A$ 上的算符仍是同一个。

## 5.3 为什么偏迹能作为状态

迹为一关系到概率的总和，但总和正确还不能排除负数。要把偏迹当作一个独立系统的状态，还必须检查正性。

**命题 5.4（线性、保迹与正性）。** 设 $\mathcal H_A,\mathcal H_B$ 为非零有限维复内积空间。两个偏迹都是从 $\mathcal H_{AB}$ 上的线性算符到相应保留空间上的线性算符的线性映射。对任意联合算符 $T$，有
$$
\operatorname{tr}(\operatorname{Tr}_B T)=\operatorname{tr}T
=\operatorname{tr}(\operatorname{Tr}_A T).
$$
若 $T$ 正半定，则 $\operatorname{Tr}_B T$ 与 $\operatorname{Tr}_A T$ 都正半定。特别地，联合密度算符的两个偏迹都是密度算符。

**证明。** 定义 5.2 中的两个和都对 $T$ 线性。在命题 5.3 的两条迹等式中分别取 $S=I_A$、$U=I_B$，便得到保迹性。

设 $T$ 正半定。对式 (5.1) 中任一插入映射 $J$，即某个 $V_j$ 或 $W_i$，$J^\dagger T J$ 自伴，因为 $T=T^\dagger$。对 $J$ 的定义域中的每个向量 $x$，有
$$
\langle x,J^\dagger TJx\rangle=\langle Jx,TJx\rangle\ge 0.
$$
所以两个和都是自伴算符，且其二次型是非负数之和。联合密度算符还具有迹一，故它的两个偏迹满足密度算符的全部条件。$\square$

**定义 5.5（约化密度算符）。** 设 $\rho$ 是两个非零有限维系统 $A,B$ 的联合密度算符。称
$$
\rho_A=\operatorname{Tr}_B\rho,\qquad
\rho_B=\operatorname{Tr}_A\rho
$$
为 $\rho$ 在 $A$ 和 $B$ 上的约化密度算符，也称两个边缘。命题 5.4 保证它们确实是密度算符。

**命题 5.6（约化密度算符给出全部局部测量概率）。** 设 $\rho$ 是两个非零有限维系统 $A,B$ 的联合密度算符，$C$ 为 $A$ 或 $B$。任取 $\mathcal H_C$ 上一族两两正交、和为 $I_C$ 的正交投影 $(P_r)$。当 $C=A$ 时令 $\widehat P_r=P_r\otimes I_B$，当 $C=B$ 时令 $\widehat P_r=I_A\otimes P_r$。联合测量 $(\widehat P_r)$ 在 $\rho$ 上的每个结果概率，都等于测量 $(P_r)$ 在 $\rho_C$ 上的相应概率。$\rho_C$ 是 $\mathcal H_C$ 上具有这一性质的唯一密度算符。相应地，任意局部自伴算符 $X$ 和它在联合空间中的对应算符 $\widehat X$ 也给出相同的测量均值，其中 $\widehat X$ 按同样的方式在另一边乘单位算符。

**证明。** 按定义 5.1 的乘积算符规则，$(\widehat P_r)$ 仍由自伴投影组成，不同项的乘积为零，且和为 $I_A\otimes I_B$。第四章的测量公式适用于任意密度算符 $\sigma$ 与测量结果的正交投影 $P$：该结果概率是 $\operatorname{tr}(\sigma P)$。这里 $\rho_C$ 是密度算符，由命题 5.3 得
$$
\operatorname{tr}(\rho\widehat P_r)=\operatorname{tr}(\rho_C P_r).
$$
局部自伴算符 $X$ 的谱投影构成这样一族投影；两边用同一组特征值对相同的概率作加权求和，就得到相同的均值。

为证唯一性，设两个 $C$ 上的密度算符都给出这些概率，令 $D$ 为它们的差。$D$ 自伴，故由第二章的有限维谱定理有一组正交归一特征向量。对其中任一个单位向量 $u$，测量投影 $P=|u\rangle\langle u|$ 和它的补投影，零投影可以不列。概率相同意味着 $\operatorname{tr}(DP)=0$。在含 $u$ 的特征基上求迹，这个迹等于 $\langle u,Du\rangle$，即对应的特征值。每个特征值都为零，故 $D=0$。$\square$

**例题 5.7（正性不能从边缘反推）。** 在 $\mathbb C^2\otimes\mathbb C^2$ 上，以 $|ij\rangle=|i\rangle\otimes|j\rangle$ 记标准乘积基向量。按 $00,01,10,11$ 的顺序，取
$$
T=\operatorname{diag}(1,-1/2,-1/2,1).
$$
判断 $T$ 及它的两个偏迹是否为密度算符。

**解。** $T$ 自伴且迹为一，但它在 $|01\rangle$ 上的二次型是 $-1/2$，所以不是密度算符。由定义 5.2，对 $B$ 求和时固定第一个标签，对 $A$ 求和时固定第二个标签。两种求和都给出对角元 $1/2,1/2$，非对角元全为零。因此两个偏迹都是密度算符。只检查两边的边缘，不能断定候选联合算符是正半定的。

## 5.4 Bell 纯态的两个混合边缘

遇到写成若干乘积项之和的联合算符时，可以逐项取偏迹，不必先写出整个联合矩阵。

**命题 5.8（乘积算符的偏迹）。** 设 $\mathcal H_A,\mathcal H_B$ 为非零有限维复内积空间，$S,U$ 分别是两边任意线性算符。则
$$
\operatorname{Tr}_B(S\otimes U)=(\operatorname{tr}U)S,\qquad
\operatorname{Tr}_A(S\otimes U)=(\operatorname{tr}S)U. \tag{5.3}
$$

**证明。** 由定义 5.1 和定义 5.2，对任意 $x,y\in\mathcal H_A$，
$$
\langle x,\operatorname{Tr}_B(S\otimes U)y\rangle
=\sum_j\langle x,Sy\rangle\langle f_j,Uf_j\rangle
=(\operatorname{tr}U)\langle x,Sy\rangle.
$$
对任意 $z,w\in\mathcal H_B$，另一个偏迹的矩阵元为
$$
\langle z,\operatorname{Tr}_A(S\otimes U)w\rangle
=\sum_i\langle e_i,Se_i\rangle\langle z,Uw\rangle
=(\operatorname{tr}S)\langle z,Uw\rangle.
$$
取基向量代入便确定了两个算符的全部矩阵元。$\square$

如果两个状态 $\alpha,\beta$ 的联合描述是乘积 $\alpha\otimes\beta$，那么丢去 $B$ 后应当得到原来的 $\alpha$。式 (5.3) 正好做到这一点，因为 $\operatorname{tr}\beta=1$。这也解释了偏迹为何是求和而不是平均：若再除以 $B$ 的维数，维数大于一时连这个简单情形的迹都会变小。

**例题 5.9（Bell 纯态的边缘）。** 设 $\mathcal H_A=\mathcal H_B=\mathbb C^2$，两边取标准正交归一基 $|0\rangle,|1\rangle$。令
$$
|\Phi^+\rangle=\frac{|00\rangle+|11\rangle}{\sqrt2},
\qquad \rho_\Phi=|\Phi^+\rangle\langle\Phi^+|.
$$
求 $\rho_\Phi$ 的两个约化密度算符，并判断联合态和两个边缘各是纯态还是混合态。

**解。** $|00\rangle$ 与 $|11\rangle$ 正交且范数为一，所以 $|\Phi^+\rangle$ 是单位向量，$\rho_\Phi$ 是秩一的纯态。展开得
$$
\rho_\Phi=\frac12\sum_{r,s=0}^1
\bigl(|r\rangle\langle s|\bigr)_A\otimes
\bigl(|r\rangle\langle s|\bigr)_B.
$$
在任一边，$|r\rangle\langle s|$ 的迹为 $\delta_{rs}$：只有 $r=s$ 时，那个唯一非零的矩阵元才在对角线上。由命题 5.4 的线性和命题 5.8 的乘积公式，只有 $r=s$ 的两项留下，故
$$
\operatorname{Tr}_B\rho_\Phi
=\frac{(|0\rangle\langle0|)_A+(|1\rangle\langle1|)_A}{2}
=\frac{I_A}{2},\qquad
\operatorname{Tr}_A\rho_\Phi
=\frac{(|0\rangle\langle0|)_B+(|1\rangle\langle1|)_B}{2}
=\frac{I_B}{2}.
$$
两个边缘的秩都为二，所以都是混合态。

回到开头的问题。若把 $|00\rangle$ 和 $|11\rangle$ 的第二个标签直接擦掉，再把振幅相加，就会误把甲的状态写成 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$。测量投影 $P_+=|+\rangle\langle+|$ 可以区分这两种描述：对 $|+\rangle$，这一结果的概率为 $1$；对真实的约化态 $I_A/2$，由命题 5.6，概率是 $\operatorname{tr}((I_A/2)P_+)=1/2$。

偏迹也不一定把纯态变成混合态。式 (5.3) 表明，乘积纯态的两个边缘仍是纯态。尤其是被去掉的一边只有一维时，式 (5.1) 只有一项；唯一的插入映射把保留空间的一组正交归一基送到联合空间的一组正交归一基，因而是幺正的。此时偏迹只是通过这个映射识别两个空间，算符的秩不变。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $\mathcal H_A=\mathbb C^2$、$\mathcal H_B=\mathbb C^3$，下式中的标签取自两边的标准正交归一基。令
$$
\begin{aligned}
T={}&2|00\rangle\langle10|-\mathrm{i}|01\rangle\langle11|
+3|10\rangle\langle02|\\
&-|00\rangle\langle02|+|12\rangle\langle12|.
\end{aligned}
$$
求 $\operatorname{Tr}_B T$ 和 $\operatorname{Tr}_A T$，并直接核对三个算符的迹。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $\mathcal H_A$ 是非零有限维复内积空间，$\mathcal H_B$ 的一组正交归一基是 $f_0,f_1$。取 $x,y\in\mathcal H_A$，满足 $\|x\|^2+\|y\|^2=1$，并令
$$
\psi=x\otimes f_0+y\otimes f_1,\qquad
g_\pm=\frac{f_0\pm\mathrm{i}f_1}{\sqrt2}.
$$
分别用基 $(f_0,f_1)$ 和 $(g_+,g_-)$ 的求和公式计算 $\operatorname{Tr}_B|\psi\rangle\langle\psi|$。写明第二种计算中交叉项如何抵消。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 在例题 5.9 的空间中，比较 $\rho_\Phi$ 和
$$
\sigma=\frac12\bigl(|00\rangle\langle00|+|11\rangle\langle11|\bigr).
$$
证明它们的两个约化密度算符分别相同，但一个联合态为纯态，另一个为混合态。设两边都测量 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 所对应的投影 $P_+$ 及其补投影。分别求两个联合态下“两边都得到 $P_+$”的概率，并解释为什么这不与边缘相同矛盾。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 设 $\rho$ 是两个非零有限维系统 $A,B$ 的联合密度算符，$P$ 是 $A$ 上的正交投影，$(Q_\ell)$ 是 $B$ 上一族两两正交、和为 $I_B$ 的正交投影。考虑由 $P\otimes Q_\ell$ 和 $(I_A-P)\otimes Q_\ell$ 组成的联合测量。证明：不区分 $B$ 的结果时，$A$ 得到 $P$ 的概率为 $\operatorname{tr}((\operatorname{Tr}_B\rho)P)$。

再取两个二能级系统的联合单位向量 $\psi_p=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle$，其中 $0\le p\le1$。两边都按标准基测量。求 $A$ 读到 $0$ 的概率，以及分别给定 $B$ 读到 $0$ 或 $1$ 时，$A$ 读到 $0$ 的条件概率。说明哪些端点上的条件概率没有定义。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 设 $\psi$ 是两个非零有限维系统 $A,B$ 的联合单位向量。固定 $B$ 的一组正交归一基 $(f_j)$，写成 $\psi=\sum_j x_j\otimes f_j$，其中 $x_j\in\mathcal H_A$。证明
$$
\operatorname{rank}\bigl(\operatorname{Tr}_B|\psi\rangle\langle\psi|\bigr)
=\dim\operatorname{span}\{x_j\}.
$$
由此证明：$A$ 的约化态是纯态，当且仅当 $\psi=u\otimes v$，其中 $u,v$ 分别是两边的单位向量。

</div>
