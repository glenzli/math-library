# 第四章　粗解也用迭代：V 循环和 W 循环

只用两张网格时，细网格算出残差，粗网格精确解出修正，再把修正送回来。可是细网格加到几十万点时，隔点留下的“粗网格”也还有十几万个未知量。若在那一层仍调用直接求解器，只是把难题换了个名字。多重网格的做法是在粗网格上也继续分网格，直到最底层足够小才精确求解。新的误差有两个来源：细层允许的粗方向之外，本来就有剩余；粗方向之内，也可能因为递归求解不精确而残留。把这两部分在同一个能量内积里分开，是比较一次下探和两次下探的起点。

## 4.1 粗解不准，留下的仍是粗方向

取 $A\in\mathbb R^{n\times n}$ 对称正定，并令 $P\in\mathbb R^{n\times m}$ 满列秩，$1\le m\le n$。粗矩阵取
$$
A_{\mathrm c}=P^{\mathsf T}AP.
$$
它对称正定。记 $Q=A_{\mathrm c}^{-1}P^{\mathsf T}A$，$\Pi=PQ$，$C=I-\Pi$。按命题 3.2，$\Pi$ 是到 $\operatorname{im}P$ 的 $A$-正交投影，$C$ 投到其 $A$-正交补上。这里 $Q$ 接受的是细层**误差**：$Qe$ 是精确粗解；算法实际可用的是残差 $r=Ae$ 并限制为 $P^{\mathsf T}r$。两者没有混用。

**命题 4.1（非精确粗校正的正交恒等式）。** 设 $B_{\mathrm c}:\mathbb R^m\to\mathbb R^m$ 是任意线性粗层求解近似，粗层误差算子为 $F=I-B_{\mathrm c}A_{\mathrm c}$。若细层当前误差 $e$ 的残差用于送回 $PB_{\mathrm c}P^{\mathsf T}Ae$，剩余误差算子 $C_F$ 满足
$$
C_F=C+PFQ,\qquad
\|C_F e\|_A^2=\|Ce\|_A^2+\|FQe\|_{A_{\mathrm c}}^2.
$$
此外 $\|e\|_A^2=\|Ce\|_A^2+\|Qe\|_{A_{\mathrm c}}^2$。

**证明。** 直接按误差更新计算：
$$
e-PB_{\mathrm c}P^{\mathsf T}Ae
=e-PB_{\mathrm c}A_{\mathrm c}Qe
=(e-PQe)+P(I-B_{\mathrm c}A_{\mathrm c})Qe .
$$
第一项与 $\operatorname{im}P$ 正交，第二项在该像中，两者按能量内积正交。粗细两层的范数通过 $\|Pd\|_A^2=d^{\mathsf T}P^{\mathsf T}APd=\|d\|_{A_{\mathrm c}}^2$ 对齐，所以展开平方给出结论。最后，把 $e=Ce+PQe$ 按同样方法分解即可。

这个恒等式说的是**校正后误差的范数**。稍后还要对称地加上前后平滑，那里需要另一种量：完整误差算子对同一个向量的二次型。二者看起来相似，但粗层因子在前者中被平方，在后者中不被平方。

## 4.2 对称循环的误差二次型

设一次前平滑用某个给定的线性算子 $M$ 更新近似 $x$ 为 $x+M(b-Ax)$，误差矩阵记作 $S=I-MA$。后平滑取转置的残差修正 $M^{\mathsf T}$。若用 $S^\dagger$ 标记 $S$ 对能量内积的伴随，则
$$
S^\dagger=A^{-1}S^{\mathsf T}A=I-M^{\mathsf T}A.
$$
这是伴随的证明式，而不是要求在程序里再求一次 $A^{-1}$。对加权 Jacobi，$M$ 是对角矩阵，因此同一条平滑操作就能同时用于前后两次。

**定理 4.2（近似粗解怎样进入两网格估计）。** 在命题 4.1 的设置下，假设 $F$ 在粗层能量内积下自伴，且对任意粗向量 $d$ 有
$$
0\le\langle Fd,d\rangle_{A_{\mathrm c}}\le \eta\|d\|_{A_{\mathrm c}}^2
\qquad (0\le\eta\le1).
$$
对称误差算子 $T=S^\dagger C_F S$ 在细层能量内积下自伴且非负。记 $\|L\|_A=\sup_{v\ne0}\|Lv\|_A/\|v\|_A$，并令 $\rho=\|S^\dagger C S\|_A$、$\sigma=\|S\|_A^2$。则
$$
\begin{aligned}
\langle Tv,v\rangle_A
&=\|CSv\|_A^2+\langle FQSv,QSv\rangle_{A_{\mathrm c}},\\
\|T\|_A&\le (1-\eta)\rho+\eta\sigma.
\end{aligned}
$$

**证明。** 对粗向量 $d$ 和细向量 $u$，有
$$
\langle Pd,u\rangle_A
=d^{\mathsf T}P^{\mathsf T}Au
=\langle d,Qu\rangle_{A_{\mathrm c}}.
$$
因此 $Q$ 是 $P$ 的能量伴随，$PFQ$ 自伴；与正交投影 $C$ 相加再左右配上 $S^\dagger,S$，仍自伴。用这一伴随式和 $\langle Cu,u\rangle_A=\|Cu\|_A^2$，得到二次型恒等式，且由假设它非负。由命题 4.1 的正交分量，
$$
\|QSv\|_{A_{\mathrm c}}^2=\|Sv\|_A^2-\|CSv\|_A^2.
$$
故二次型不超过
$$
(1-\eta)\|CSv\|_A^2+\eta\|Sv\|_A^2
\le [(1-\eta)\rho+\eta\sigma]\|v\|_A^2.
$$
最后用有限维自伴算子的谱定理：在能量内积下可取标准正交特征基（也可用 $A^{1/2}$ 将该内积变换成欧氏内积）。对自伴非负算子，最大特征值等于最大单位向量二次型，也等于算子范数。于是得到所述界。

当 $F=0$，$\eta=0$，这就是精确粗校正的两网格。若只知道粗层不增加能量，即取 $\eta=1$，这个估计只剩平滑自身的界；粗解虽然不是发散的，也可能远不够好。

## 4.3 一次完整循环怎样递归下降

**定义 4.3（递归层与 V、W 循环）。** 取层号 $\ell=0,\ldots,L$，由粗到细。每层有对称正定矩阵 $A_\ell\in\mathbb R^{n_\ell\times n_\ell}$。对 $\ell\ge1$，取从层 $\ell-1$ 延拓到层 $\ell$ 的满列秩矩阵 $P_\ell$，要求 $A_{\ell-1}=P_\ell^{\mathsf T}A_\ell P_\ell$。令 $M_\ell$ 是前平滑的固定线性残差修正，后平滑取 $M_\ell^{\mathsf T}$。给定正整数 $\nu$，一次层 $\ell$ 循环按以下顺序更新：

1. 若 $\ell=0$，精确求解此层方程。
2. 否则，做一次前平滑，求新的细残差 $r$，限制为粗残差 $r_{\mathrm c}=P_\ell^{\mathsf T}r$。
3. 把粗修正初值设为零，用较低层的同型循环对同一个方程 $A_{\ell-1}c=r_{\mathrm c}$ 连做 $\nu$ 次。每次从上一次的粗近似接着做；绝不是每次都从零重新开始。
4. 将最终得到的 $P_\ell c$ 加到细近似，再做一次后平滑。

$\nu=1$ 称为 V 循环，$\nu=2$ 称为 W 循环。即使最粗层第一遍就精确解出，按此定义再调用一遍也不改变值。只调用零次不在这一定义内。

**命题 4.4（递推中出现的是粗误差的幂）。** 记 $E_\ell$ 为一次所定义循环的误差算子，$S_\ell=I-M_\ell A_\ell$。以 $Q_\ell=A_{\ell-1}^{-1}P_\ell^{\mathsf T}A_\ell$、$C_\ell=I-P_\ell Q_\ell$ 表示此层的粗坐标映射和精确粗校正后的剩余投影，则
$$
E_0=0,\qquad
E_\ell=S_\ell^\dagger\bigl(C_\ell+P_\ell E_{\ell-1}^{\,\nu} Q_\ell\bigr)S_\ell.
$$
若每层 $\|S_\ell\|_{A_\ell}\le1$，则每个 $E_\ell$ 自伴、非负，且 $\|E_\ell\|_{A_\ell}\le1$。

**证明。** 最粗层精确求解，给出 $E_0=0$。假定较低层的一次循环对任一初值和右端都有相同的线性误差算子 $E_{\ell-1}$。粗解从零开始，初始粗误差就是粗方程的精确解；连做 $\nu$ 次后，该误差乘上 $E_{\ell-1}^{\,\nu}$。用命题 4.1，粗更新后的细层误差为 $C_\ell+P_\ell E_{\ell-1}^{\,\nu}Q_\ell$ 作用于前平滑后的误差；再接上后平滑得到公式。此式只依赖固定矩阵，不依赖初值或右端，闭合了归纳。若低层自伴且非负、谱在 $[0,1]$ 内，取正整数幂保持这些性质。定理 4.2 用 $\eta=\|E_{\ell-1}\|_{A_{\ell-1}}^\nu$ 给出高层同样自伴非负；$\rho_\ell=\|S_\ell^\dagger C_\ell S_\ell\|_{A_\ell}\le\|S_\ell\|_{A_\ell}^2\le1$，故高层范数也不超过一。由最粗层启动归纳。

## 4.4 两网格好用，能否推到所有层

**定理 4.5（一个 W 循环的统一界）。** 在命题 4.4 的条件下，设 $\rho_\ell\le\rho_*<1/2$ 对所有 $\ell\ge1$ 成立。用 W 循环（$\nu=2$）时，
$$
\|E_\ell\|_{A_\ell}\le\frac{\rho_*}{1-\rho_*}\qquad\text{对所有 }\ell.
$$
只用定理 4.2 的同一信息对 V 循环估计，则可保证 $\|E_\ell\|_{A_\ell}\le1-(1-\rho_*)^\ell$；若 $0<\rho_*<1/2$，这个上界随层数趋于一，并不说明真实的 V 循环变慢。

**证明。** 记 $\delta_\ell=\|E_\ell\|_{A_\ell}$。由定理 4.2 和命题 4.4，
$$
\delta_\ell\le\rho_\ell+(1-\rho_\ell)\delta_{\ell-1}^{\,\nu}
\le \rho_*+(1-\rho_*)\delta_{\ell-1}^{\,\nu}.
$$
最后一步用 $0\le\delta_{\ell-1}\le1$，此时右边对 $\rho_\ell$ 单调非减。对 $\nu=2$，令 $d=\rho_* /(1-\rho_*)\in[0,1)$，则 $\rho_*+(1-\rho_*)d^2=d$。从 $\delta_0=0\le d$ 出发，右边作为 $\delta_{\ell-1}$ 的函数单调非减，归纳得 $\delta_\ell\le d$。对 $\nu=1$，从同一个起点反复应用线性上界，得 $\delta_\ell\le1-(1-\rho_*)^\ell$。$\rho_*=0$ 时两种界都为零。

按第 2 章的模型，若逐层精确的两网格界为 $1/9$，W 循环的这个统一界就是 $1/8$。一次具体 V 循环可能比上式的估计好得多；要证明这一点，需要知道粗投影剩下的误差与**平滑实际已经减少的能量**之间有什么联系，而不仅是各自的最大值。

递归还有成本上的差别。设从最粗到最细，未知数满足 $n_\ell$ 与 $2^\ell$ 同阶，层外工作即每次访问用于稀疏矩阵乘法、平滑、限制和延拓的成本至多常数倍 $n_\ell$，底层固定大小且精确解成本有界。设 $W_\ell$ 为一次循环成本，则 $W_\ell\le c n_\ell+\nu W_{\ell-1}$，其中 $c>0$ 与层无关。展开后，每往下深入 $d$ 层有 $\nu^d$ 次访问，且每次成本至多常数倍 $n_\ell 2^{-d}$。于是 V 循环的总成本为 $O(n_\ell)$，W 循环在这种一维翻倍层次上为 $O(n_\ell(\ell+1))=O(n_\ell(1+\log n_\ell))$。这些估计假定层矩阵和传递算子已经给出，不包括额外的建层或编译开销。

关于两种递归顺序和成本计数，可对照 Long Chen 的 [《Introduction to Multigrid Methods》](https://www.math.uci.edu/~chenlong/226/MGintroduction.pdf) 第 3 节、图 5；关于粗误差引入两网格估计，见其 [《Recursive Proofs for Multigrid Methods》](https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf) 第 1.2、2.2 节。上面只在所述自伴、正定与 Galerkin 条件下证明了界。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 取 $A=\operatorname{diag}(2,3)$、$P=(1,0)^{\mathsf T}$、$S=\operatorname{diag}(3/4,1/4)$，粗层误差是标量算子 $F=\eta I$，$0\le\eta\le1$。求 $T$ 及其能量范数，并比较定理 4.2 的上界；对于哪些 $\eta$ 取到上界？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$P=(1,0)^{\mathsf T}$、$e=(1,2)^{\mathsf T}$。算出精确粗解、精确粗校正的剩余误差；若粗层使用 $B_{\mathrm c}=\tfrac14 I$，从残差得到的修正和剩余误差又是什么？不用展开剩余误差向量的平方，先用命题 4.1 计算其能量范数平方，再直接核对。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 在一个理想化工作量模型中，层 $\ell$ 的每次访问本地恰做 $2^\ell$ 个工作单位，底层精确解恰做一个单位。由定义 4.3 计数，证明 V、W 从层 $\ell$ 各运行一次的工作量分别为 $2^{\ell+1}-1$ 与 $(\ell+1)2^\ell$。把达到底层的调用都算进去。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 假定各层 $\rho_\ell\le1/9$。仅用定理 4.5 证明中的标量递推，从 $\delta_0=0$ 出发，给出第二层和第三层的 V 循环上界，以及第二层的 W 循环上界。再证明若把 W 循环的标量不等式逐层换成等号，产生的数列趋向 $1/8$，而不是从第一层就等于 $1/8$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 若只假设 $F$ 能量自伴、$\|F\|_{A_{\mathrm c}}\le\eta\le1$，但允许 $\langle Fd,d\rangle_{A_{\mathrm c}}$ 为负，定理 4.2 的算子范数上界是否还成立？证明你的判断。取 $A=I_2$、$P=(1,0)^{\mathsf T}$、$S=I_2/2$、$F=-I/2$，检查 $T$ 是否仍非负。

</div>
