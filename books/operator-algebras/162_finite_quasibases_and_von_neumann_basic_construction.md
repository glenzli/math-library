# 第一百六十二章　有限拟基与 von Neumann 基本构造的迹

前面的有限矩阵计算揭示了 Jones 投影的夹心关系、基本构造与迹指数。为了把这一结构推广到无限维有限 von Neumann 代数，需要以条件期望替代矩阵块平均，并以有限的非交换重建系统替代矩阵正交基。本章假设包含具有一个有限拟基，证明其条件期望平方空间等距嵌入有限直和中，Jones 基本构造恰为矩阵 von Neumann 代数的一个角。由此不用预先假设抽象指数理论，即可构造基本构造上的规范有限迹，并在因子情形导出归一迹、指数和对偶条件期望公式。

## 162.1　Jones 投影与有限拟基

设 $N\subseteq M$ 是共享单位的有限 von Neumann 代数包含，$\tau$ 为 $M$ 的忠实正规归一迹。记 $E=E_N:M\to N$ 为唯一保迹正规条件期望。它在迹平方空间 $L^2(M,\tau)$ 上投影到 $L^2(N,\tau|_N)$，记此投影为 $e_N$，将 $M$ 通过左乘 $L_x$ 作用在迹平方空间。

由条件期望的双模性质，
$$
e_N L_x e_N=L_{E(x)} e_N\quad(x\in M).
\tag{162.1}
$$
在没有歧义时，下文把 $L_x$ 简写为 $x$。记 $M_1=W^*(M,e_N)$ 为基本构造。

**定义。** 若存在有限族 $v_1,\ldots,v_r\in M$ 使得所有 $x\in M$ 都满足
$$
x=\sum_{i=1}^r v_i E(v_i^*x),
\tag{162.2}
$$
称该族为条件期望 $E$ 的有限拟基（这里使用同一族及其伴随的对偶形式）。对 (162.2) 取伴随并将 $x^*$ 换回 $x$，也得到
$$
x=\sum_i E(xv_i)v_i^*.
\tag{162.3}
$$
拟基不要求线性独立，也不要求其元素之间条件期望正交。它是精确有限重建系统，而不是单纯的稠密生成族。

**命题 162.1（拟基的迹平方等距）。** 如果有有限拟基，定义
$$
U(x)=(E(v_1^*x),\ldots,E(v_r^*x))^{\mathsf T},\quad
P=(E(v_i^*v_j))_{i,j=1}^r\in M_r(N).
$$
则 $P=P^*=P^2$，且 $U$ 延拓为从 $L^2(M,\tau)$ 到 $P L^2(N)^r$ 的酉映射。

**证明。** 条件期望保伴随给 $P=P^*$。由 (162.2)，
$$
(P^2)_{ij}=\sum_k E(v_i^* v_k)E(v_k^*v_j)
=E\left(v_i^*\sum_k v_kE(v_k^*v_j)\right)=E(v_i^*v_j).
$$
另一方面，对 $x,y\in M$，使用重建式和 $E$ 双模性质，
$$
\begin{aligned}
\sum_i E(x^*v_i)E(v_i^*y)
&=E\left(x^*\sum_i v_iE(v_i^*y)\right)=E(x^*y).
\end{aligned}
$$
取迹得 $\langle Ux,Uy\rangle_{L^2(N)^r}=\tau(x^*y)$，所以 $U$ 是等距并延拓。且 $PUx=Ux$。对于任意 $\mathbf n=(n_i)_i\in N^r$，令 $x=\sum_i v_i n_i$，则 $Ux=P\mathbf n$。因 $N^r$ 在 $L^2(N)^r$ 稠密，且等距的完备像闭合，得像恰为 $P L^2(N)^r$，故结论成立。证毕。

## 162.2　矩阵角中的基本构造

在向量列空间中，$M_r(N)$ 通过左乘矩阵作用。将 $P M_r(N) P$ 作用限制到 $P L^2(N)^r$，这是一个以 $P$ 为单位的 von Neumann 代数，并且该表示忠实：若 $A=PAP$ 在 $P L^2(N)^r$ 上为零，则在整个列空间上也为零，因为它在 $(1-P)L^2(N)^r$ 上自动为零；而原矩阵左乘表示忠实。

**定理 162.2（有限拟基的基本构造）。** 在命题 162.1 的酉映射下，
$$
U M_1 U^*=P M_r(N)P.
\tag{162.4}
$$
并且 $M_1$ 恰为所有 $xe_Ny$（$x,y\in M$）的有限线性张成。

**证明。** 对 $x\in M$，右 $N$-线性及重建给
$$
U(xz)_i=\sum_j E(v_i^* x v_j)E(v_j^*z)\quad(z\in M).
$$
故 $U x U^*$ 由矩阵 $(E(v_i^* x v_j))$ 作用于 $P$ 列空间；该矩阵落在矩阵角内（左右乘 $P$ 后利用 (162.2)、(162.3) 均不变）。同理 $Ue_NU^*$ 由列 $U1=(E(v_i^*))_i$ 与其伴随行之积给出，因为对于 $z\in M$，
$$
U(E(z))=(U1)E(z),\qquad
(U1)^*Uz=E(1^*z)=E(z)
$$
（后式来自命题 162.1 证明中的 $N$-值内积恒等式）。因此生成基本构造的算子都落在该角内。

更一般地，$U(xe_Ny^*)U^*$ 的矩阵等于 $(Ux)(Uy)^*$，因为对 $z\in M$，
$$
xe_Ny^*(z)=xE(y^*z),
$$
而 $(Uy)^*Uz=E(y^*z)$。令 $x=v_i n$、$y=v_j$，其中 $n\in N$，则 $Ux=P e_i n$、$Uy=P e_j$（$e_i$ 表示第 $i$ 标准列），得到矩阵 $P E_{ij}(n)P$，其中 $E_{ij}(n)$ 仅在第 $i,j$ 位置为 $n$。任意 $PAP\in P M_r(N)P$ 可将 $A$ 按有限个矩阵项展开，因此落在上述夹心生成元的有限线性张成中。两向包含得到 (162.4) 及张成结论。证毕。

特别地，重建公式还给
$$
\sum_i v_i e_N v_i^*=1_{M_1}.
\tag{162.5}
$$
它对稠密的 $M\subseteq L^2(M)$ 作用恰为 (162.2)，故作为有界算子恒成立。

## 162.3　规范迹及拟基独立性

在矩阵代数 $M_r(N)$ 上取未归一的有限迹 $\mathrm{tr}_r\otimes\tau|_N$，即对角项迹之和。通过定理 162.2 将其限制到矩阵角并拉回 $M_1$，得到有限忠实正规迹 $\operatorname{Tr}_1$。

**定理 162.3（基本构造的规范有限迹）。** 对 $x,y\in M$，
$$
\operatorname{Tr}_1(xe_Ny)=\tau(xy),\qquad
\operatorname{Tr}_1(e_N)=1,\qquad
\operatorname{Tr}_1(1)=\sum_i\tau(v_i^*v_i).
\tag{162.6}
$$
$\operatorname{Tr}_1$ 及其总质量与所选有限拟基无关。

**证明。** $xe_Ny$ 的矩阵为 $(Ux)(U(y^*))^*$，取未归一矩阵迹并用 $\tau|_N$ 的迹性得到
$$
\begin{aligned}
\operatorname{Tr}_1(xe_Ny)&=\sum_i\tau(E(v_i^*x)E(y v_i))\\
&=\sum_i\tau(E(y v_i)E(v_i^*x))
=\tau(E(yx))=\tau(xy).
\end{aligned}
$$
中间求和使用 (162.2) 和双模性质。取 $x=y=1$ 得 Jones 投影的迹为一。再取单位对应 $P$ 的矩阵迹，得 $\operatorname{Tr}_1(1)=\sum_i\tau(E(v_i^*v_i))=\sum_i\tau(v_i^*v_i)$。因 (162.4) 证明 $M_1$ 为夹心算子的有限线性张成，第一式唯一确定整个基本构造的迹，故与拟基无关。证毕。

定义指数元
$$
z_E=\sum_i v_i v_i^*\in M.
$$

**命题 162.4（指数元中心性及独立性）。** $z_E$ 是 $M$ 中正可逆中心元，并且独立于拟基。

**证明。** 正性显然。用两种重建式，对 $x\in M$，
$$
\begin{aligned}
x z_E
&=\sum_{i,j}v_j E(v_j^*xv_i)v_i^*\\
&=\sum_jv_j(v_j^*x)=z_E x.
\end{aligned}
$$
因此 $z_E$ 中心。写行 $V=(v_1,\ldots,v_r)$、列 $c=(E(v_i^*))_i$，重建单位给 $Vc=1$，所以
$$
1=Vcc^*V^*\le\|c\|^2 VV^*=\|c\|^2z_E,
$$
其中 $\|c\|>0$。这证明可逆性。若 $(w_j)$ 为另一拟基，则
$$
\sum_i v_i v_i^*=\sum_{i,j}w_jE(w_j^*v_i)v_i^*
=\sum_j w_j w_j^*,
$$
最后使用原拟基的 (162.3)。故独立于所选拟基。证毕。

由迹循环性，$\operatorname{Tr}_1(1)=\tau(z_E)$；对原代数上的元素也有
$$
\operatorname{Tr}_1(x)=\sum_i\tau(xv_i v_i^*)=\tau(x z_E)\qquad(x\in M),
$$
因为 (162.5) 将 $x$ 展成夹心和。于是总质量与指数元吻合，但在一般非因子情形 $z_E$ 不必是标量。

## 162.4　因子情形的对偶条件期望

假设进一步 $M,N$ 都是因子。由命题 162.4，有 $z_E=d1$，其中 $d=\tau(z_E)>0$。矩阵角 $P M_r(N)P$ 是因子 $M_r(N)$ 的非零角，仍是因子，因此 $M_1$ 为有限因子。定义归一迹 $\tau_1=d^{-1}\operatorname{Tr}_1$，则
$$
\tau_1|_M=\tau,\qquad \tau_1(e_N)=1/d.
$$
因此在这里，有限拟基包含的基本构造迹指数是 $d=\tau_1(e_N)^{-1}$。

**定理 162.5（对偶条件期望）。** 令 $E_M:M_1\to M$ 为保 $\tau_1$ 的条件期望，采用原代数迹等于 $\tau$ 的识别，则
$$
E_M(xe_Ny)=d^{-1}xy\qquad(x,y\in M).
\tag{162.7}
$$

**证明。** 由规范迹公式，对任意 $a\in M$，
$$
\tau(a E_M(xe_Ny))=\tau_1(a x e_N y)=d^{-1}\tau(a x y).
$$
故 $\tau(a(E_M(xe_Ny)-d^{-1}xy))=0$ 对所有 $a$ 成立，取 $a$ 为括号差的伴随，忠实性给差为零。证毕。

例如当 $N=M_d\otimes I_r\subset M_d\otimes M_r=M$，第 35 章的拟基 $v_{ij}=1\otimes\sqrt r\,E_{ij}$ 的指数元为 $r^2 1$，因此本章迹指数等于 $r^2$，恢复有限矩阵结果。这里假设有限拟基为起点，并未证明所有有限 Jones 指数的包含一定具有这样的拟基；后续指数理论会进一步讨论其充要条件。

## 习题

[查看本章题解](SOLUTIONS.md#第一百六十二章)

<div data-mb-exercise="ch162-ex01">

**练习 162.1（有限重建的等价式）。** 证明若有限族 $v_i\in M$ 满足 $\sum_i v_i e_N v_i^*=1$ 作为 $L^2(M)$ 上的算子恒等式，则其满足 (162.2) 的拟基重建条件。

</div>

<div data-mb-exercise="ch162-ex02">

**练习 162.2（过完备拟基）。** 假设 $(v_i)_{i=1}^r$ 为拟基，取整数 $k\ge2$，将每个 $v_i$ 换成 $k$ 个相同的 $v_i/\sqrt k$。证明仍是拟基，指数元不变，并说明何时不能把拟基长度当作迹指数。

</div>

<div data-mb-exercise="ch162-ex03">

**练习 162.3（正交拟基）。** 若额外有 $E(v_i^*v_j)=\delta_{ij}1_N$，说明基本构造与 $M_r(N)$ 同构，并求 $\operatorname{Tr}_1(1)$。若 $M$ 为因子，求归一 Jones 投影迹。

</div>

<div data-mb-exercise="ch162-ex04">

**练习 162.4（指数元独立性）。** 设 $(v_i),(w_j)$ 是两个有限拟基。除了用规范迹的唯一性之外，直接利用两套重建式证明 $\sum_i v_i v_i^*=\sum_j w_j w_j^*$，并求其迹。

</div>

<div data-mb-exercise="ch162-ex05">

**练习 162.5（对偶期望的矩阵例）。** 对 $N=\mathbb C1\subset M=M_2$，用标准矩阵拟基求 $d$。在基本构造中计算 $E_M(E_{12} e_N E_{21})$ 和 Jones 投影的对偶期望。

</div>
