# 第四十三章　扩张怎样由商到冠代数的一张映射重建

Toeplitz 代数中的连续符号只看见算子模紧之后的样子。若不先知道中间代数，只给定要放入的理想和最后留下的商，能否反过来重建完整扩张？先让中间元素在理想上左右相乘，就得到乘子；再把理想自身模掉，剩下的一张 Busby 映射便准确记录了应该允许哪些提升。

## 43.1　把提升送到乘子，再模掉理想

**定义 43.1（扩张与冠代数）。** $C^*$ 代数的扩张是正合列
$$
0\longrightarrow \mathcal I \longrightarrow \mathcal E
 \xrightarrow{q} \mathcal B\longrightarrow0,
$$
其中将 $\mathcal I$ 视为 $\ker q$ 所给的闭双侧理想，$q$ 为满星同态。不要求各代数含幺或各映射保幺。记 $Q(\mathcal I)=M(\mathcal I)/\mathcal I$ 为冠代数，$p:M(\mathcal I)\to Q(\mathcal I)$ 是其商映射。它是 $C^*$ 代数，由[第三十八章](38_approximate_identities_and_closed_ideals.md)的商范数结果保证。

对 $x\in\mathcal E$，定义 $j(x)\in M(\mathcal I)$ 的双中心化子为 $L_x(i)=xi$、$R_x(i)=ix$。理想条件确保两边留在 $\mathcal I$，次乘性给出有界性，结合律及伴随给出[第四十一章](41_multiplier_algebras_and_extension_of_representations.md)的相容式与星同态性质，因此 $j:\mathcal E\to M(\mathcal I)$ 是收缩星同态。在 $\mathcal I$ 上它就是原来的乘子嵌入。由于 $p(j(i))=0$ 对 $i\in\mathcal I$ 成立，定义
$$
\tau(q(x))=p(j(x)).
\tag{43.1}
$$
若 $q(x)=q(y)$，则 $x-y\in\mathcal I$，所以右侧不随提升选择而变。由 $q$ 满射和 $p\circ j$ 保持运算，$\tau:\mathcal B\to Q(\mathcal I)$ 是星同态，称为扩张的 Busby 映射。

这里用到的范数事实可由连续函数演算直接核对。任一星同态 $\Phi$ 复合目标代数的等距表示，按命题 38.4 的证明得到收缩性。若 $\Phi$ 单射但使某个 $a$ 的范数严格变小，则对 $h=a^*a$ 有 $\|\Phi(h)\|<\|h\|$。连续函数 $f(t)=\max(t-\|\Phi(h)\|,0)$ 在 $0$ 取零，在 $\|h\|$ 取正值，而在 $\Phi(h)$ 的正谱上为零。用无常数项多项式逼近 $f$，收缩性保证 $\Phi(f(h))=f(\Phi(h))=0$。但 $f(h)\ne0$，与单射矛盾。故单射星同态等距，特别地，满星同态的商与其像的范数相同。

## 43.2　从映射重建包含所有提升的代数

**定理 43.2（Busby 拉回）。** 给定任意星同态 $\tau:\mathcal B\to Q(\mathcal I)$，令
$$
\mathcal E_\tau=\{(m,b)\in M(\mathcal I)\oplus\mathcal B:p(m)=\tau(b)\}.
\tag{43.2}
$$
以分量运算和最大值范数，这是以 $\mathcal I$ 为理想、以 $\mathcal B$ 为商的扩张，其中注入为 $i\mapsto(i,0)$，商映射为 $(m,b)\mapsto b$。它的 Busby 映射就是 $\tau$。反过来，原扩张由 $(j,q):\mathcal E\to\mathcal E_\tau$ 等距星同构到这一拉回，且同构在理想和商上给出恒等。

**证明。** (43.2) 由保持运算的等式定义，所以对线性、乘法和伴随封闭；$p$、$\tau$ 连续，因此它还是范数闭子代数。第二坐标为零当且仅当 $m\in\ker p=\mathcal I$，正合性在中间成立。对 $b\in\mathcal B$，商映射 $p$ 满射，选 $m$ 使 $p(m)=\tau(b)$，证明第二坐标的满射性。由 $(m,b)$ 在 $(i,0)$ 上的左右乘法得到的乘子正是 $m$，所以按 (43.1) 算回去就是 $\tau$。

对原扩张，(43.1) 保证 $(j,q)$ 的像位于拉回中。如果 $q(x)=0$ 且 $j(x)=0$，则 $x\in\mathcal I$ 且在其自身的乘子嵌入中为零，故 $x=0$。若 $(m,b)$ 属于拉回，取原扩张中的任一提升 $q(x)=b$。由于 $p(j(x))=\tau(b)=p(m)$，有 $m-j(x)=i\in\mathcal I$；用 $x+i$ 作新的提升，便得到恰好为 $(m,b)$ 的像。故这是双射星同态，也就由单射等距性得到等距结论。理想与商上的恒等性由公式直接给出。$\mathcal I=0$ 时按 $M(0)=Q(0)=0$ 理解，拉回就是 $0\oplus\mathcal B$；$\mathcal B=0$ 时拉回成为 $\mathcal I\oplus0$。

**命题 43.3（本质性与分裂检测）。** 记 $\operatorname{Ann}_{\mathcal E}(\mathcal I)=\{x\in\mathcal E:x\mathcal I=0\}$。则
$$
\ker\tau=q(\operatorname{Ann}_{\mathcal E}(\mathcal I)),\qquad
\operatorname{Ann}_{\mathcal E}(\mathcal I)\cap\mathcal I=\{0\}.
\tag{43.3}
$$
因此 $\mathcal I$ 在扩张中本质，当且仅当 $\tau$ 单射。扩张有星同态截面 $s:\mathcal B\to\mathcal E$（即 $qs=\operatorname{id}_{\mathcal B}$），当且仅当存在星同态 $\ell:\mathcal B\to M(\mathcal I)$ 使 $p\ell=\tau$。本命题不要求截面保幺。

**证明。** $x\mathcal I=0$ 当且仅当 $j(x)=0$，因为在双中心化子表述中，零左侧映射唯一决定零乘子。故从这样的 $x$ 得到 $\tau(q(x))=0$。若 $\tau(q(x))=0$，则 $j(x)$ 属于乘子代数中的 $\mathcal I$，可唯一写作 $j(i)$；因此 $x-i$ 消灭 $\mathcal I$，且 $q(x-i)=q(x)$，得到反向包含。若 $x\in\mathcal I$ 且 $x\mathcal I=0$，取右因子 $x^*\in\mathcal I$，则 $\|x\|^2=\|xx^*\|=0$。所以 $q$ 在消灭子上单射，(43.3) 得到所述本质性等价。

若有截面，用 $\ell=j\circ s$ 得到提升，因 $p j s=\tau q s=\tau$。若有提升，则 $b\mapsto(\ell(b),b)$ 是 (43.2) 内的星同态截面，再经定理 43.2 送回原扩张即可。仅有线性提升或逐个选代表不够，因为截面必须保持乘法与伴随。

## 43.3　Toeplitz 扩张的冠代数读数

[第十九章](19_toeplitz_extension_and_hardy_compression.md)的扩张在 Hardy 空间 $H=H^2(\mathbb T)$ 上以 $\mathcal I=\mathcal K(H)$ 为理想，以 $C(\mathbb T)$ 为商。由第四十一章，乘子代数是 $\mathcal B(H)$，其冠代数是通常所称的 Calkin 代数 $\mathcal B(H)/\mathcal K(H)$。对符号 $\varphi$ 用 Toeplitz 压缩 $T_\varphi$ 提升，得到 $\tau(\varphi)=p(T_\varphi)$。特别地 $\tau(z)=p(S)$，因为 $S^*S=I_H$、$SS^*=I_H-P_0$，且 $P_0$ 秩一，所以 $p(S)$ 是冠代数中的酉元。

这个酉元不能由一个星同态提升整个 $C(\mathbb T)$。若有这样的 $\ell$，令 $P=\ell(1)$、$U=\ell(z)$。$I_H-P$ 为紧投影，因而有限秩：若其像无限维，就含正交单位向量列，违反紧性。$U^*U=UU^*=P$，所以 $U$ 在 $PH$ 上是酉，在 $(I_H-P)H$ 上为零，核与余核同维，Fredholm 指数为零。另一方面 $p(U)=p(S)$，即 $U-S$ 紧，由[第二十章](20_toeplitz_fredholm_index_and_winding.md)的紧扰动指数不变性，$\operatorname{ind}U=\operatorname{ind}S=-1$，矛盾。这个论证连不保幺的星同态截面也排除，因为不保幺只多出有限维的共同核与余核，不能改变指数。

## 习题

[查看本章题解](SOLUTIONS.md#第四十三章)

<div data-mb-exercise="ch43-ex01">

**练习 43.1（把收敛序列写成拉回）。** 设 $\mathcal I=c_0$，$\mathcal E=c$ 为全体收敛复序列，$\mathcal B=\mathbb C$，$q$ 取序列的极限。求 $\tau$，描述 (43.2) 中的全部有序对，并判断扩张是否本质、是否分裂。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2（一个伸不到理想上的分量）。** 对一般 $\mathcal I,\mathcal B$，取 $\mathcal E=\mathcal I\oplus\mathcal B$、$q$ 是第二投影。计算 $j$、$\tau$ 和消灭子，验证 (43.3)，并明确给出星同态截面。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3（奇偶尾部送到两个商坐标）。** 对 $\mathcal I=c_0(\mathbb N)$ 与 $\mathcal B=\mathbb C^2$，令 $u$ 为偶数坐标的指示序列，取 $\tau(\lambda,\mu)=\lambda p(u)+\mu p(1-u)$。证明 $\tau$ 是单射星同态，刻画拉回对应的序列代数，并计算其中一个元素的商范数。判断该扩张是否分裂。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4（冠代数幂的任何提升）。** 在 Toeplitz 扩张中，对 $k\in\mathbb Z$，说明 $p(T_{z^k})$ 为 $p(S)^k$。证明任何有界算子 $V$ 满足 $p(V)=p(S)^k$ 都是 Fredholm，且 $\operatorname{ind}V=-k$。因此何时能在这个类中选到一个酉提升？

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5（拉回何时有单位）。** 假定 $\mathcal B$ 为非零含幺代数，$\mathcal I$ 非零。证明 $\mathcal E_\tau$ 含幺当且仅当 $\tau(1_\mathcal B)=p(1_{M(\mathcal I)})$，并给出单位。取 $\mathcal I=c_0,\mathcal B=\mathbb C$，分别用零映射和来自练习 43.1 的映射举例。

</div>
