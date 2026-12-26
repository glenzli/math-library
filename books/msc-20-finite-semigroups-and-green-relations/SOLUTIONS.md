# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** 由 $xy=x$，右乘无法改变第一个元素，故 $aS^1=\{a\}$。左乘时 $sa=s$ 对每个 $s\in S$ 成立。因此 $S^1a=S$，这里新乘子 $1$ 只重复给出本来就在左理想中的 $a$。双边主理想也为 $S$。所以 $\mathcal R,\mathcal H$ 类都是单点，而 $\mathcal L,\mathcal D,\mathcal J$ 各有一个类 $S$。若 $e$ 为左单位，则同时有 $ex=e$ 和 $ex=x$ 对所有 $x$ 成立。在三元素集合中，这两个条件无法同时满足。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** 对指数 $k\ge2$，乘关系 $a^4=a^2$ 得 $a^{k+2}=a^k$。所有非负幂可化成 $1,a,a^2,a^3$。乘法交换，左右和双边主理想相同。$1$ 生成全幺半群，$a$ 生成 $\{a,a^2,a^3\}$，$a^2,a^3$ 都生成 $\{a^2,a^3\}$。因此五种等价关系的类都是 $\{1\},\{a\},\{a^2,a^3\}$。$1$ 与 $a^2$ 幂等。$a^2\ne a$，而 $(a^3)^2=a^6=a^2\ne a^3$，故其余两个元素均不幂等。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** 若 $b=au$ 且 $a=bv$，则对每个 $s\in S$，$sb=(sa)u$ 且 $sa=(sb)v$。所以 $sa\mathcal R sb$。在两点集 $\{1,2\}$ 上取恒等变换 $f$ 与交换两个点的变换 $g$，因为 $g^2=f$，二者由右乘 $g$ 互相得到，故 $f\mathcal R g$。但是 $fc_1=c_1$ 和 $gc_1=c_2$。对任意 $k$，$c_i k=c_i$，因而两个常值映射生成不同的右主理想。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 选 $u,v$ 使 $b=au$、$a=bv$。命题 1.3 给出 $L_a\to L_b$ 的双射 $x\mapsto xu$，逆为 $y\mapsto yv$。若 $x\in H_a$，则 $xu\in L_b$，又有 $xu\mathcal R x\mathcal R a\mathcal R b$，其中第一步是引理的单侧结论。故 $xu\in H_b$。反向应用同一引理得，对 $y\in H_b$，$yv\in L_a$ 且 $yv\mathcal R y\mathcal R b\mathcal R a$，所以 $yv\in H_a$。两个映射互逆，故同样限制为 $H_a,H_b$ 之间的双射。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 因为 $pq=1$，$1$ 属于 $p$ 的双边主理想，故 $1\mathcal J p=p1$。定理 1.5 的左侧结论给出 $1\mathcal L p$，所以有 $t$ 使 $tp=1$。结合律推出 $t=t(pq)=(tp)q=q$，于是 $qp=1$。进一步，若 $xy$ 可逆且逆为 $z$，有 $x(yz)=1$。刚证明的结论使 $x$ 可逆。再由 $y=x^{-1}(xy)$ 得 $y$ 也是可逆元的积，故可逆。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** $g$ 的像为 $\{1,2\}$，两点都被 $f$ 送到 $1$，故 $fg=(1,1,1,1)$，秩降为一。而 $f$ 的像为 $\{1,3\}$，这两个点落在 $g$ 的不同纤维，故 $gf=(1,1,2,2)=g$，秩为二。两函数都把 $1,2$ 放在一块、把 $3,4$ 放在另一块，故 $f\mathcal L g$。它们的像分别为 $\{1,3\}$ 和 $\{1,2\}$，所以不满足 $\mathcal R$ 或 $\mathcal H$。秩相同使它们满足 $\mathcal D$ 和 $\mathcal J$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 取 $u=(1,3,1,1)$ 与 $v=(1,1,3,1)$。有 $gu=(2,3,2,2)$，其中 $v(2)=1,\ v(3)=3$，因此 $vgu=(1,3,1,1)=f$。若有 $g=v'fu'$，复合的秩至多是 $\operatorname{rk}f=2$，而 $g$ 的像 $\{2,3,4\}$ 有三个点，矛盾。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 类型 $1+3$ 的划分有 $\binom41=4$ 个，类型 $2+2$ 的划分有 $\binom42/2=3$ 个。选两个像点有 $\binom42=6$ 种，每个像与核的组合有 $2!$ 个变换，故秩二变换数为 $6(4+3)2=84$。若要求幂等，每个块各选一个点作为代表便唯一决定变换。类型 $1+3$ 各有 $1\cdot3=3$ 个选择，贡献 $4\cdot3=12$。类型 $2+2$ 各有 $2\cdot2=4$ 个选择，贡献 $3\cdot4=12$。相加得 $24$，与 $\binom42 2^{4-2}=24$ 一致。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 为输出 $3$ 选原像 $1$，为输出 $2$ 选原像 $3$，并把其余输入送到 $1$。所得 $g=(1,3,1,1)$ 的秩为二。计算得 $fg=(3,2,3,3)$ 与 $gf=(1,1,3,3)$。$fg$ 固定自己的像 $\{2,3\}=A_f$，所以 $fgf=f$，且 $(fg)^2=fg$。$gf$ 固定自己的像 $\{1,3\}=A_g$，所以 $gfg=g$，且 $(gf)^2=gf$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** 若 $J$ 是非空双边理想，取 $g\in J$ 的秩为 $J$ 内最大值 $r$。定理 2.1 给出每个秩至多 $r$ 的 $f$ 都属于 $T_XgT_X\subseteq J$。由最大值定义有反包含，故 $J=I_r$。反过来，左乘和右乘都不增加秩，所以每个 $I_r$ 都是双边理想。秩一的变换恰为常值映射 $c_x$，相乘满足 $c_xc_y=c_x$。若 $n>1$，有多个不同的幂等元 $c_x$，而群内幂等元只能是单位元。因此 $I_1$ 不是群。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**解答 3.1。** $A=\{1,3\}$，且 $eT_Xe$ 的元素都是 $u\circ e$，其中 $u:A\to A$。两道常值变换给出 $(1,1,1),(3,3,3)$，恒等与交换两个点给出 $e=(1,1,3)$ 和 $s=(3,3,1)$。常值变换在 $A$ 上不为双射，因而在局部幺半群中不可逆。$e$ 是单位，$s^2=e$，所以 $s$ 的逆就是 $s$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**解答 3.2。** 同一个核划分下，每个 $r$ 元像集对应一个 $\mathcal H$ 类。该类为群，恰当且仅当它含幂等元，由定理 3.1 与命题 2.4 等价于每块恰取一个像点。各块可独立选其代表，因此群类数为 $\prod_{j=1}^r n_j$。每个群有 $r!$ 个元素，因为它同构于像集的置换群，而且不同像对应互不相交的类。大小为 $1,2,2$ 时有 $1\cdot2\cdot2=4$ 个群，元素总数为 $4\cdot3!=24$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**解答 3.3。** 以 $1_G$ 表示恒等置换，$\tau$ 表示交换 $1,2$。各行的 $q_\Pi$ 依次为 $(1,2,2),(1,1,2),(1,2,1)$。对于某个像集，按其递增次序读取 $q_\Pi$ 的两个值。$1,2$ 给出 $1_G$，$2,1$ 给出 $\tau$，两个相同值给出零。于是
$$
 P=\begin{pmatrix}
 1_G&1_G&0\\
 0&1_G&1_G\\
 1_G&0&\tau
 \end{pmatrix}.
$$
第三行第三列的核块为 $\{1,3\},\{2\}$，像点为 $2,3$。第一块的唯一代表是 $3$，第二块的唯一代表是 $2$。故幂等元为 $(3,2,3)$。它在 (3.1) 中的置换是 $\tau$，确实有 $\tau\cdot\tau\cdot\tau=\tau$，满足乘法判据。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**解答 3.4。** 记 $p=P_{\Pi,A}\in G$。这一格的乘法在置换坐标中是 $\sigma\ast\tau=\sigma p\tau$。映射 $\sigma\mapsto\sigma p$ 为双射，且 $(\sigma\ast\tau)p=(\sigma p)(\tau p)$，故是到 $G$ 的同构。单位元的置换坐标为 $p^{-1}$，其三元组为 $(A,p^{-1},\Pi)$。若 $P_{\Pi,A}=0$，格内任意两元素的积在秩层商中都是吸收元 $0$，而原来两个变换的复合在更低秩层。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**解答 3.5。** 设同一个变换的旧坐标为 $i_A\sigma q_\Pi$，新坐标为 $\widetilde i_A\widetilde\sigma\widetilde q_\Pi=i_A\alpha_A\widetilde\sigma\beta_\Pi q_\Pi$。利用 $i_A$ 单射与 $q_\Pi$ 满射可消去两端，得 $\widetilde\sigma=\alpha_A^{-1}\sigma\beta_\Pi^{-1}$。乘置换不改变 $q_\Pi i_B$ 的秩，故矩阵的零位置不变。非零处有 $\widetilde P_{\Pi,B}=\beta_\Pi P_{\Pi,B}\alpha_B$。因此在该位置非零时，两个三元组的新坐标积的置换为
$$
 (\alpha_A^{-1}\sigma\beta_\Pi^{-1})
 (\beta_\Pi P_{\Pi,B}\alpha_B)
 (\alpha_B^{-1}\tau\beta_\Theta^{-1})
 =\alpha_A^{-1}(\sigma P_{\Pi,B}\tau)\beta_\Theta^{-1}.
$$
这正是把旧积换成新编号的公式。零位置处两种编号的积都等于 $0$，所以新编号给出同一个半群的坐标表示。

</div>
