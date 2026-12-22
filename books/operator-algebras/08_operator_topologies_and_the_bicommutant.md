# 第八章　弱、强算子闭包与双交换子

在 $\ell^2$ 上，收敛数列给出一批对角算子。偶数坐标保留、奇数坐标舍去的投影，对角列不收敛，所以它不在这批算子中。然而只要先保留有限多个偶数坐标，逐步往后补，就能在**任意一条事先给定的向量**上逼近这个投影。这种逼近比算子范数收敛弱，并且恰好补出所有有界对角算子。

[第五章](05_concrete_cstar_spectrum_and_order.md)以范数闭包来保存连续演算。这里改问：若只要求在有限多条向量上逼近，含幺星子代数的闭包怎样识别？答案不需要先猜近似序列；它由哪些算子能够交换决定。

## 8.1　先说清楚观察什么

设 $H$ 是非零复 Hilbert 空间，内积对第二变量线性，记所有有界线性算子的代数为 $\mathcal B(H)$。

**定义 8.1（两种算子拓扑）。** **强算子拓扑**（SOT）由半范数 $T\mapsto\|Tx\|$（$x\in H$）定义；**弱算子拓扑**（WOT）由半范数 $T\mapsto|\langle y,Tx\rangle|$（$x,y\in H$）定义。前者的一个邻域可以指定有限条向量 $x_1,\ldots,x_n$，要求 $T$ 与目标算子在这些向量上的差都足够小；后者只要求有限多个矩阵元的差足够小。对任意网 $(T_\lambda)$，有
$$
T_\lambda\to T\text{（范数）}
\quad\Longrightarrow\quad
T_\lambda\to T\text{（SOT）}
\quad\Longrightarrow\quad
T_\lambda\to T\text{（WOT）}.
$$
前一箭头来自 $\|(T_\lambda-T)x\|\le\|T_\lambda-T\|\|x\|$；后一箭头来自 Cauchy–Schwarz 不等式。定义用邻域，也可以用于需要网、不一定能靠序列描述的闭包。

固定 $B$ 后，映射 $T\mapsto BT$ 和 $T\mapsto TB$ 对两种拓扑都连续。就 SOT 而言，分别用 $\|BTx\|\le\|B\|\|Tx\|$ 和“在向量 $Bx$ 上测试 $T$”；就 WOT 而言，矩阵元分别化为 $\langle B^*y,Tx\rangle$ 与 $\langle y,T(Bx)\rangle$。取伴随在 WOT 中连续，因为 $\langle y,T^*x\rangle=\overline{\langle x,Ty\rangle}$。但取伴随在 SOT 中未必连续，乘法在 WOT 中也未必联合连续；可以在单侧移位的幂上看到两处区别，见练习 8.1。

## 8.2　与所有给定算子交换的集合

**定义 8.2（交换子与双交换子）。** 对任一集合 $\mathcal S\subseteq\mathcal B(H)$，记
$$
\mathcal S'=\{B\in\mathcal B(H):BS=SB\text{ 对所有 } S\in\mathcal S\},
\qquad \mathcal S''=(\mathcal S')'.
$$
每个交换子都是含单位的复代数：与同一个 $S$ 交换的两个算子的和、数乘与积仍与它交换。它是 WOT 闭的，因为 $BS=SB$ 等价于每个 $\langle y,(BS-SB)x\rangle$ 为零，而这些是 $B$ 的 WOT 连续函数。若 $\mathcal S$ 对取伴随封闭，则它的交换子也对取伴随封闭：取交换等式的伴随，并让原来的 $S^*$ 遍历整个 $\mathcal S$ 即可。

由定义总有 $\mathcal S\subseteq\mathcal S''$。因此对任何 $\mathcal S$，
$$
\overline{\mathcal S}^{\,\mathrm{SOT}}
\subseteq \overline{\mathcal S}^{\,\mathrm{WOT}}
\subseteq \mathcal S''.
\tag{8.1}
$$
第一个包含来自拓扑比较；第二个来自双交换子是 WOT 闭集且包含 $\mathcal S$。这个不等式只用到“集合”的条件。要证反向，必须知道有哪些代数运算可以做。

## 8.3　为什么同一个算子能同时逼近多条向量

**定理 8.3（双交换子定理）。** 若 $\mathcal A\subseteq\mathcal B(H)$ 是包含环境单位 $I$ 的星子代数（不预设范数闭），则
$$
\mathcal A''=\overline{\mathcal A}^{\,\mathrm{SOT}}
=\overline{\mathcal A}^{\,\mathrm{WOT}}.
\tag{8.2}
$$

**证明。** 由 (8.1)，只需证明 $\mathcal A''\subseteq\overline{\mathcal A}^{\,\mathrm{SOT}}$。先取 $T\in\mathcal A''$ 与一条向量 $x\in H$，令
$$
M=\overline{\{ax:a\in\mathcal A\}}.
$$
这是一闭线性子空间；因 $\mathcal A$ 为代数，$M$ 对每个 $a\in\mathcal A$ 不变；又因 $a^*\in\mathcal A$，对 $M^\perp$ 也不变：若 $u\in M^\perp,v\in M$，则 $\langle v,au\rangle=\langle a^*v,u\rangle=0$。设 $P_M$ 为相应正交投影。两部分都不变，便有 $aP_M=P_M a$，即 $P_M\in\mathcal A'$。$I\in\mathcal A$ 保证 $x\in M$，所以 $P_Mx=x$；由于 $T$ 与 $P_M$ 交换，$P_MTx=Tx$。也就是说，$Tx\in M$，因此能用某个 $ax$ 任意逼近。

但对两条不同的向量分别逼近，所得的两个 $a$ 可能不同。现在取有限多条 $x_1,\ldots,x_n$，在 $H^{\oplus n}$ 上用对角代数
$$
\mathcal A^{(n)}=\{\operatorname{diag}(a,\ldots,a):a\in\mathcal A\}.
$$
这不是可以在每个坐标任意选 $a$ 的直积；同一个 $a$ 才是需要的。把 $H^{\oplus n}$ 上的算子写成 $n\times n$ 块矩阵 $B=(B_{ij})$，逐块相乘表明，$B$ 与每个 $\operatorname{diag}(a,\ldots,a)$ 交换当且仅当各 $B_{ij}$ 都在 $\mathcal A'$ 中。因为 $T\in\mathcal A''$，$\operatorname{diag}(T,\ldots,T)$ 便与这些块矩阵都交换，属于 $(\mathcal A^{(n)})''$。

将第一段的**单向量**结论应用于这个代数、这个二重交换算子和向量 $(x_1,\ldots,x_n)$。沿对角作用的同一个 $a$ 可使
$$
\sum_{j=1}^{n}\|(T-a)x_j\|^2
=\bigl\|\operatorname{diag}(T-a,\ldots,T-a)(x_1,\ldots,x_n)\bigr\|^2
<\varepsilon^2.
$$
于是它在每个指定向量上的误差均小于 $\varepsilon$。有限向量族和 $\varepsilon>0$ 任意，所以 $T$ 在强闭包中，完成证明。

具体含幺星子代数若已经弱闭，便是**冯·诺依曼代数**；由 (8.2)，要求强闭或要求等于双交换子也等价。定理所给的逼近没有同时承诺可限制 $\|a\|\le\|T\|$；这个额外的范数控制不是把上面最后一步再说一遍就能得到的。

## 8.4　对角算子与所有有界算子

**例题 8.4（有收敛对角列的强闭包）。** 取 $\ell^2(\mathbb N_+)$ 上的 $\mathcal A$ 为所有收敛对角列给出的算子。它含投影 $P_j$（只保留第 $j$ 个坐标）。若 $T$ 与所有 $P_j$ 交换，则 $Te_j=P_jTe_j$，故 $Te_j$ 是 $e_j$ 的标量倍，$T$ 必为对角算子。反之，一切有界对角算子都与 $\mathcal A$ 交换。因此 $\mathcal A'=\mathcal D$，其中 $\mathcal D$ 是所有有界对角算子；同一论证给 $\mathcal D'=\mathcal D$。所以 $\mathcal A''=\mathcal D$。

也可直接看强逼近：把任一有界对角列 $d$ 截断为仅保留前 $N$ 项的列 $d^{(N)}$，它在 $\mathcal A$ 内。对固定向量 $x$，
$$
\|(d-d^{(N)})x\|^2
=\sum_{j>N}|d_j|^2|x_j|^2
\le\|d\|_\infty^2\sum_{j>N}|x_j|^2\ \longrightarrow\ 0 .
$$
这里用对角列本身简记相应算子。取 $d_j$ 为偶数处 $1$、奇数处 $0$，便得到前文的投影。它到 $\mathcal A$ 的范数距离恰为 $1/2$：任一收敛列的极限为 $c$ 时，误差的上确界至少为 $\max(|c|,|1-c|)\ge1/2$；恒为 $1/2$ 的列取到界。强闭包因而严格大于原来的范数闭代数。

**例题 8.5（有限秩方向足以决定交换子）。** 设 $H$ 无限维，$\mathcal K(H)$ 为紧算子，取 $\mathcal A=\mathbb C I+\mathcal K(H)$。与 $\mathcal A$ 交换的 $B$ 必须与每个一维正交投影交换，所以每条直线都在 $B$ 下不变。对两个线性无关的向量 $x,y$，比较 $Bx,By,B(x+y)$ 可知三个方向的标量都相等；对线性相关方向本就相同，故 $B$ 为标量算子。反之标量算子总交换，因此 $\mathcal A'=\mathbb C I$ 且 $\mathcal A''=\mathcal B(H)$。也可用显式截断说明：设 $P_F$ 为向一个有限维子空间 $F$ 的正交投影。对任意 $T\in\mathcal B(H)$，$TP_F$ 有有限秩；取 $F$ 包含需要检验的全部向量，就能让 $TP_F$ 在这些向量上与 $T$ **完全相等**。所以这里的强闭包是整个 $\mathcal B(H)$。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $\ell^2(\mathbb N_+)$ 上令 $Se_j=e_{j+1}$。证明 $S^n$ 弱收敛到 $0$ 但不强收敛到 $0$，且 $S^{*n}$ 强收敛到 $0$。用它们说明取伴随不保持强收敛、两个弱收敛序列的逐项乘积不一定弱收敛到对应乘积。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在 $\mathbb C^n\otimes\mathbb C^m$ 上取 $\mathcal A=\{a\otimes I_m:a\in M_n(\mathbb C)\}$，$n,m\ge1$。直接用矩阵单位 $E_{ij}$ 证明 $\mathcal A'=I_n\otimes M_m(\mathbb C)$，并计算 $\mathcal A''$。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 令 $H=H_1\oplus H_2$，两项均非零，$P$ 是到 $H_1$ 的投影，取 $\mathcal A=\{\lambda P:\lambda\in\mathbb C\}$。求其交换子、双交换子与强闭包，指出定理 8.3 的哪个条件不能省。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在 $\ell^2(\mathbb N_+)$ 上取单侧移位 $S$、$\mathcal A=\mathbb C I+\mathcal K(H)$。求 $S$ 到 $\mathcal A$ 的范数距离，并用有限秩算子显式强逼近 $S$。提示：紧算子把标准基向量送到一个范数趋零的序列。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 令 $\mathcal L=\{A\in M_2(\mathbb C):\operatorname{Tr}(A)=0\}$。证明对任意向量 $x$ 和任意目标矩阵 $T$，总能选 $A\in\mathcal L$ 使 $Ax=Tx$；但不存在一个 $A\in\mathcal L$ 能让它在两条标准基向量上同时与 $I$ 的作用相差小于 $1$。说明这与定理 8.3 中使用对角放大的理由怎样对应。

</div>
