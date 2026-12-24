# 第四十八章　Skolem–Noether 与双中心化子：两个嵌入怎样只差一次共轭

一个子代数嵌进更大的代数里，换一种嵌法可能处处看起来不同。若两者都是中心单的，那么可以证明：它们只差乘上一个可逆元素再乘其逆。与之相配的是另一个问题：哪些元素与整个子代数交换？把这个中心化子与原子代数放在一起，恰好重建母代数。本章前一问用简单模的重数回答，后一问在代数闭底域用矩阵单位算完，再下降回来。

## 48.1 两个嵌入只改变左作用

**定理（Skolem–Noether）。** 设 $A,B$ 为中心单 $k$ 代数，$\varphi,\psi:B\to A$ 是两个含幺 $k$-代数嵌入。存在 $u\in A^\times$，使对所有 $b\in B$，

$$
 \psi(b)=u\varphi(b)u^{-1}.
$$

**证明。** 令 $R=B\otimes A^{\mathrm{op}}$。反代数仍中心单，故由[第四十七章](47_central_simple_envelopes_and_scalar_extension.md)的张量积定理，$R$ 中心单。通过两个嵌入，分别让 $R$ 在同一空间 $A$ 上作用：

$$
 (b\otimes a^{\mathrm{op}})\cdot_\varphi x=\varphi(b)xa,\qquad
 (b\otimes a^{\mathrm{op}})\cdot_\psi x=\psi(b)xa.
$$

两个模有相同的底域维数。单的有限维半单代数只有一种简单左模，各有限维模是它的若干份直和，因此相同维数保证两者同构。取这样的同构 $T$。两份模的右 $A$ 作用相同，所以 $T(x)=T(1)x=ux$。$T$ 可逆给某个 $v$ 满足 $uv=1$，而左乘 $u$ 的单射性作用于 $u(vu-1)=0$，可知 $vu=1$，于是 $u$ 是单位。若再使用左 $B$ 作用的等变性，得到 $u\varphi(b)=\psi(b)u$，即所求。

特别地，中心单 $k$ 代数的每个 $k$-代数自同构都是内自同构。若允许同时改变底域的作用，便不是这里的 $k$-线性问题，不能未经约定沿用结论。

## 48.2 先在矩阵里找交换的一半

对含幺子代数 $B\subseteq A$，记 $C_A(B)=\{a\in A:ab=ba,\ b\in B\}$。给 $B$ 取一组 $k$-基后，这个条件是一组线性方程，所以延拓标量与求中心化子可交换：它是一个线性映射的核，张上域扩张保持正合。

先设底域代数闭，且嵌入 $M_r(k)\hookrightarrow M_N(k)=\operatorname{End}_k(V)$。记 $E_{ij}$ 为小矩阵代数的矩阵单位作用，令 $W=E_{11}V$。$V$ 可分成各个 $E_{ii}V$，映射 $v\mapsto E_{i1}v$ 给 $W$ 到 $E_{ii}V$ 的同构，逆为 $E_{1i}$。于是

$$
 V\simeq k^r\otimes W,
$$

小矩阵代数只作用在第一个因子上。与全部 $E_{ii}$ 交换的算子要保持各分量；再与 $E_{ij}$ 交换，则所有分量上的同一坐标算子必须一致。于是中心化子正是 $I_r\otimes\operatorname{End}_k(W)$。这个计算也解释为什么含幺嵌入必须要求 $r\mid N$：各个矩阵单位的对角块有一样大的像。

## 48.3 将矩阵计算下降到原底域

**定理（中心单子代数的双中心化子）。** 若 $A$ 中心单，且 $B\subseteq A$ 是共享单位的中心单 $k$ 子代数，记 $C=C_A(B)$。则 $C$ 中心单，乘法映射

$$
 B\otimes_k C\longrightarrow A,\qquad b\otimes c\longmapsto bc
$$

是代数同构，且 $C_A(C)=B$。

**证明。** 扩张到代数闭包后，$B$、$A$ 都变成矩阵代数，$C$ 的扩张恰是这个新嵌入的中心化子。上一节将它识别为 $M_m(\bar k)$，并将乘法映射识别为两个矩阵因子对 $\bar k^r\otimes\bar k^m$ 的作用，因此扩张后的乘法映射是同构。原映射的核、余核是有限维空间；若它们扩张至 $\bar k$ 后为零，在原底域也必为零，所以原映射同构。

同样地，$\Phi_C$ 扩张后是矩阵代数的包络同构，故原 $\Phi_C$ 也是同构，包络判据给出 $C$ 中心单。最后在矩阵模型中，$I_r\otimes M_m$ 的中心化子是 $M_r\otimes I_m$（对调两个张量因子，重复矩阵单位论证）；再用中心化子与扩张可交换并下降，就得到 $C_A(C)=B$。

从而 $\dim_k A=(\dim_k B)(\dim_k C)$，次数也相乘。这里的“中心单子代数”要在**同一个底域 $k$** 下判断。若把它换成任意半单子代数，中心化子可能分块，乘法映射也不必是同构。

## 习题

<div data-mb-exercise="ch48-ex01">

证明每个 $M_n(k)$ 的 $k$-代数自同构可写成由一个可逆矩阵共轭。若两个可逆矩阵给出同一个自同构，它们相差什么？

</div>

<div data-mb-exercise="ch48-ex02">

在 $M_6(k)\simeq M_2(k)\otimes M_3(k)$ 中取 $B=M_2(k)\otimes I_3$。求其中心化子、双中心化子及两个因子的维数。

</div>

<div data-mb-exercise="ch48-ex03">

说明不存在含幺嵌入 $M_2(k)\hookrightarrow M_3(k)$，却存在不保持单位的嵌入。指出两种说法为何不矛盾。

</div>

<div data-mb-exercise="ch48-ex04">

取 $B=\{\operatorname{diag}(a,b,b):a,b\in k\}\subset M_3(k)$。求中心化子并证明 $B\otimes C_A(B)\to A$ 不可能是同构。哪条假设失败了？

</div>

<div data-mb-exercise="ch48-ex05">

由实四元数 $\mathbb H$ 在自身上左乘，得到它到 $M_4(\mathbb R)$ 的含幺嵌入。求像的中心化子，再说明所有其它含幺实代数嵌入为何都可由这一嵌入共轭得到。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
