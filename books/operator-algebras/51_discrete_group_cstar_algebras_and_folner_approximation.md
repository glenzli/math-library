# 第五十一章　有限窗口怎样逼近离散群的平移算子

给一个离散群，每个群元素都能把群本身的坐标平移；也能用别的酉算子来表示同一群。如果只保留群自身的平移，原则上可能丢掉其他表示看见的范数。本章从左正则表示读出两种群代数，再用边界相对很小的有限窗口同时保住所有表示的范数，并构造完全正矩阵逼近。

## 51.1　群代数的两种表示范数

设 $G$ 为离散群，单位为 $e$。代数群代数 $\mathbb C[G]$ 的元素为形式有限和 $x=\sum_g a_g[g]$，以 $[g][h]=[gh]$、$[g]^*=[g^{-1}]$ 延拓乘法与伴随。在 $\ell^2(G)$ 的标准基 $(\delta_h)_{h\in G}$ 上定义左正则表示
$$
\lambda_g\delta_h=\delta_{gh},\qquad
\lambda(x)=\sum_g a_g\lambda_g .
$$
每个 $\lambda_g$ 是酉，因为它置换标准基；逆是 $\lambda_{g^{-1}}$。群乘法公式给 $\lambda_g\lambda_h=\lambda_{gh}$。若 $\lambda(x)=0$，作用于 $\delta_e$ 得 $\sum_g a_g\delta_g=0$，故 $x=0$。这样 $\|x\|_r=\|\lambda(x)\|$ 是一个 $C^*$ 范数，其完备化 $C_r^*(G)$ 称为约化群 $C^*$ 代数。

另一种范数以每个酉表示为测试，
$$
\|x\|_u=\sup_{U}\left\|\sum_g a_gU_g\right\|,
$$
其中 $U_g$ 满足 $U_gU_h=U_{gh}$、$U_e=I$。由于 $\lambda$ 是其中一个表示，而每个表达式都不超过 $\sum_g|a_g|$，这是一个有限并且非退化的范数。每个测试都是星同态，所以对 $x^*x$ 的结果取上确界，得到 $C^*$ 恒等式；其余范数和乘法性质同样由表示继承。其完备化 $C^*(G)$ 称为全群 $C^*$ 代数。代数张量不在这里出现；这两个范数并不是上一章的两个张量范数，只是同样用到了「一个固定实现」与「所有实现」的区别。恒等延拓给满星同态 $C^*(G)\to C_r^*(G)$，因为有范数比较、稠密像与 $C^*$ 同态值域闭性。

## 51.2　Følner 窗口使两种群范数相等

**定义 51.1（Følner 条件）。** 称 $G$ 满足 Følner 条件，若对任意有限集 $K\subset G$ 和 $\varepsilon>0$，存在非空有限集 $F\subset G$，使
$$
\frac{|gF\mathbin{\triangle}F|}{|F|}<\varepsilon\qquad(g\in K).
\tag{51.1}
$$
这里 $\triangle$ 是集合对称差。因为平移不改变 $|F|$，有
$|F\cap gF|/|F|=1-|gF\mathbin{\triangle}F|/(2|F|)$。

**定理 51.2（Følner 范数比较）。** 若 $G$ 满足 Følner 条件，则 $\|x\|_u=\|x\|_r$ 对每个 $x\in\mathbb C[G]$ 成立，因而全群代数到约化群代数的自然满星同态为等距同构。

**证明。** 给任一酉表示 $U$，作用空间为 $H$。在 $H\otimes\ell^2(G)$ 上定义 $W(\xi\otimes\delta_t)=U_{t^{-1}}\xi\otimes\delta_t$。它对每个坐标作酉变换，逆用 $U_t$，故 $W$ 为酉。逐坐标计算给
$$
W(U_g\otimes\lambda_g)W^*(\xi\otimes\delta_t)
=U_{(gt)^{-1}}U_gU_t\xi\otimes\delta_{gt}
=\xi\otimes\delta_{gt}.
$$
因此 $\|\sum_g a_g U_g\otimes\lambda_g\|=\|\lambda(x)\|$，这里用非零空间上与单位张量不改变范数；$H=0$ 时测试值本来为零。

对非空有限 $F$ 令 $\zeta_F=|F|^{-1/2}\sum_{t\in F}\delta_t$。沿 $\xi\mapsto\xi\otimes\zeta_F$ 作等距压缩，有
$$
\left\|\sum_g a_g\,\frac{|F\cap gF|}{|F|}\,U_g\right\|\le\|\lambda(x)\|.
$$
因为 $\langle\zeta_F,\lambda_g\zeta_F\rangle=|F\cap gF|/|F|$，这就是上述压缩中的系数。对 $x$ 的有限支撑取 Følner 窗口，上述加权和在范数下任意接近 $\sum_g a_g U_g$：差的范数至多为 $\sum_g |a_g|(1-|F\cap gF|/|F|)$。由 (51.1) 令误差消失，得到 $\|U(x)\|\le\|\lambda(x)\|$。对全部 $U$ 取上确界，和早有的另一方向合起来即得结论。这个步骤没有在一个无限窗口上求平均，而是在每个固定的有限支撑上控制窗口边界。

## 51.3　有限窗口也构造完全正矩阵逼近

**定理 51.3（约化群代数的窗口逼近）。** 若 $G$ 满足 Følner 条件，则 $C_r^*(G)$ 满足 (49.2)，从而是核的。对每个非空有限 $F$，可选择含幺完全正映射
$$
C_r^*(G)\xrightarrow{\ \phi_F\ }\mathcal B(\ell^2(F))
 \xrightarrow{\ \psi_F\ } C_r^*(G)
$$
使
$$
\psi_F\phi_F(\lambda_g)=\frac{|gF\cap F|}{|F|}\lambda_g
\qquad(g\in G).
\tag{51.2}
$$

**证明。** $\phi_F$ 取原算子到 $\ell^2(F)$ 的压缩，故含幺且完全正。对有限空间的矩阵单位 $E_{s,t}$，设 $\psi_F(E_{s,t})=|F|^{-1}\lambda_{st^{-1}}$。为核对所有矩阵级的正性，定义
$$
V_F\xi=|F|^{-1/2}\sum_{t\in F}\delta_t\otimes\lambda_{t^{-1}}\xi .
$$
它等距，因为求和的第一坐标相互正交，且每个 $\lambda_{t^{-1}}$ 酉。对单个矩阵单位，
$$
V_F^*(E_{s,t}\otimes I)V_F
=|F|^{-1}\lambda_s\lambda_{t^{-1}}
=|F|^{-1}\lambda_{st^{-1}} .
$$
这给出 $\psi_F$ 的等距压缩表示，并且像由有限个正则算子线性生成，确实落在 $C_r^*(G)$ 中，所以 $\psi_F$ 也是含幺完全正映射。$\phi_F(\lambda_g)$ 在 $(s,t)$ 处为一当且仅当 $s=gt$，否则为零。因此回到群代数时，所有非零项都是同一个 $\lambda_g/|F|$；这类对的数目为 $|gF\cap F|$，得到 (51.2)。

对 $C_r^*(G)$ 的有限子集，先把每个元素用有限群多项式近似，合并成一个有限支撑集。选一个 Følner 窗口，使 (51.2) 在这些群元素上同时接近恒等，便能使它在给定的有限群多项式上接近恒等。两张图的复合是收缩，因此原元素与多项式之间的范数误差左右各至多出现一次，取最初误差足够小即得 (49.2)。核性由[第四十九章](49_completely_positive_approximation_and_nuclearity.md)定理 49.3 给出。结合定理 51.2，在 Følner 条件下全群代数也有同样结论。

## 习题

[查看本章题解](SOLUTIONS.md#第五十一章)

<div data-mb-exercise="ch51-ex01">

**练习 51.1（整数平移的三角权重）。** 取 $G=\mathbb Z$、$F_N=\{0,\ldots,N-1\}$。计算 (51.2) 对整数 $k$ 的系数。用它对每个固定的群多项式给出一个显式的范数误差上界，并证明这些窗口满足 Følner 条件。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2（有限群的窗口可以没有误差）。** 若 $G$ 有限，取 $F=G$。证明 $\psi_F\phi_F$ 恰为恒等，且 $\phi_F$ 是包含在 $M_{|G|}(\mathbb C)$ 里的忠实含幺星表示。证明 $\phi_F\psi_F$ 是到该表示像的条件期望。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3（单位坐标给出的忠实迹）。** 对任意离散群，令 $\tau(T)=\langle\delta_e,T\delta_e\rangle$，$T\in C_r^*(G)$。证明它是迹态，并对群多项式 $x=\sum_g a_g[g]$ 计算 $\tau(\lambda(x)^*\lambda(x))$。再用右平移说明 $\tau$ 在整个 $C_r^*(G)$ 上忠实。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4（两个生成元的自由群没有这类窗口）。** 令 $G$ 为自由群 $F_2$，$S$ 为两个自由生成元及其逆。把用 $S$ 作左平移得到的无向 Cayley 图视为一棵四正则树（无圈性由约化词给出）。对非空有限 $F\subset G$ 计数其内边和出界边，证明至少有一个 $s\in S$ 满足 $|sF\setminus F|>|F|/2$，于是 (51.1) 失败。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5（从有限窗口读到平凡表示）。** 在满足 Følner 条件的任意 $G$ 上，证明 $x=\sum_g a_g[g]\mapsto\sum_g a_g$ 延拓为 $C_r^*(G)$ 上的含幺星同态到 $\mathbb C$。给出一条不直接引用定理 51.2、而使用 $\zeta_F$ 的向量读数的证明。

</div>
