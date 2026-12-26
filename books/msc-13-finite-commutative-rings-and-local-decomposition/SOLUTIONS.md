# 习题解答

## 第一章

[返回第一章习题](01_finite_rings_and_local_factors.md#习题)

<div data-mb-solution="answer-finring-01-mod-eighteen" data-mb-for="finring-01-mod-eighteen">

**1.1。** $\mathbb Z/18\mathbb Z$ 的极大理想对应于 $\mathbb Z$ 中包含 $(18)$ 的极大理想，所以只有 $(2)$、$(3)$ 的像。它们的交为 $(6)$，非零但平方为零，因此最小 $N$ 为 $2$。$(2)^2=(4)=(2)$ 在模 $18$ 下成立，因为 $5\cdot4=20\equiv2$；$(3)^2=(9)$。两个商分别为 $\mathbb Z/2\mathbb Z$ 与 $\mathbb Z/9\mathbb Z$，且原环同构于它们的直积。

</div>

<div data-mb-solution="answer-finring-01-overlap-powers" data-mb-for="finring-01-overlap-powers">

**1.2。** $4(-2)+9(1)=1$。所以 $4\mathbb Z+9\mathbb Z=\mathbb Z$，而 $9$ 模 $4$ 为 $1$、模 $9$ 为 $0$。取 $\bar 9\in\mathbb Z/36\mathbb Z$ 即可；它的平方与本身的差为 $81-9=72$，故它也是幂等元。

</div>

<div data-mb-solution="answer-finring-01-idempotent-structure" data-mb-for="finring-01-idempotent-structure">

**1.3。** 每个因子都是局部环，所以幂等元在每个坐标只能是 $0$ 或 $1$。共有 $2^3=8$ 个幂等元，原始的恰为 $(1,0,0),(0,1,0),(0,0,1)$。一个元素幂零当且仅当各坐标都幂零；反方向可取三个幂零指数的最大值。前两个域只有零幂零元，第三因子的幂零元是 $0,2\bmod4$，所以 $J=\{0\}\times\{0\}\times(2)$。在这个例子中，只有第三个坐标给 $J$ 提供非零元素。

</div>

<div data-mb-solution="answer-finring-01-dual-number-units" data-mb-for="finring-01-dual-number-units">

**1.4。** 每个元素为 $a+bt$，$a,b\in\mathbb F_3$。$a\ne0$ 时逆为 $a^{-1}(1-a^{-1}bt)$；$a=0$ 时其平方为零，无法可逆。故单位数为 $2\cdot3=6$，非单位正好是理想 $(t)$，它是唯一极大理想。局部环的幂等元只能是 $0,1$，这也由命题 1.4 的第一步直接得出。

</div>

<div data-mb-solution="answer-finring-01-no-nilpotents" data-mb-for="finring-01-no-nilpotents">

**1.5。** 如果没有非零幂零元素，则 $J=0$。式 (1.1) 可取 $N=1$，把 $R$ 写成全部有限域 $R/\mathfrak m_i$ 的直积。反过来，有限域没有非零幂零元素。直积中若一个元素的幂为零，其每个坐标的同次幂都为零，所以所有坐标都为零。

</div>

## 第二章

[返回第二章习题](02_finite_chain_rings_and_ideal_layers.md#习题)

<div data-mb-solution="answer-finring-02-four-layers" data-mb-for="finring-02-four-layers">

**2.1。** $\mathfrak m=(t)$，最小幂零指数为 $4$，所以全体理想为 $R,(t),(t^2),(t^3),0$。由式 (2.3)，单位数为 $2^{4-1}(2-1)=8$。依次做理想大小差，阶 $0,1,2,3$ 的元素数为 $16-8=8,\ 8-4=4,\ 4-2=2,\ 2-1=1$，加上零共十六个元素。

</div>

<div data-mb-solution="answer-finring-02-same-chain-distinct-rings" data-mb-for="finring-02-same-chain-distinct-rings">

**2.2。** 模 $8$ 的链为 $R\supset(2)\supset(4)\supset0$，截断多项式环的链为 $R\supset(t)\supset(t^2)\supset0$。每个相邻的加法商都由相应的前一层幂的像生成，大小为 $2$。模 $8$ 环里重复相加八次才使 $1$ 为零，所以其加法阶为 $8$。多项式环以 $\mathbb F_2$ 为底，$1+1=0$ 且 $1\ne0$，所以加法阶为 $2$。

</div>

<div data-mb-solution="answer-finring-02-square-zero-finite" data-mb-for="finring-02-square-zero-finite">

**2.3。** 三个系数各有 $3$ 种取值，故共有 $3^3=27$ 个元素。常数项可从两个非零值任选，所以单位数为 $2\cdot3^2=18$。极大理想的线性子空间有零、全空间和 $(3^2-1)/(3-1)=4$ 条线，共六个真理想，加全环为七个理想。$\mathbb F_3x$ 与 $\mathbb F_3y$ 是两个不同的一维理想。

</div>

<div data-mb-solution="answer-finring-02-orders-under-products" data-mb-for="finring-02-orders-under-products">

**2.4。** 写 $x=\pi^a u,y=\pi^b v$，其中 $u,v$ 均为单位，则 $xy=\pi^{a+b}uv$，而 $uv$ 仍是单位。如果 $a+b\ge\ell$，$\pi^{a+b}=0$，故积为零。否则 $\pi^{a+b}$ 生成严格链中的非零理想，乘单位不改变它生成的理想，所以阶为 $a+b$。对 $x^r$，同理 $x^r=\pi^{ar}u^r$，为零恰在 $ar\ge\ell$ 时成立。若 $a\ge1$，故最小正指数为 $\lceil\ell/a\rceil$。

</div>

<div data-mb-solution="answer-finring-02-ideals-of-product" data-mb-for="finring-02-ideals-of-product">

**2.5。** 若 $I$ 为 $A\times B$ 的理想，对 $(a,b)\in I$，分别乘以 $(1,0),(0,1)$，得到 $(a,0),(0,b)\in I$。定义 $I_A=\{a:(a,0)\in I\}$、$I_B=\{b:(0,b)\in I\}$，它们各是一个因子里的理想，且 $I\subseteq I_A\times I_B$。反过来，任一这样的 $(a,b)$ 是这两个 $I$ 中元素的和，故属于 $I$，于是 $I=I_A\times I_B$。

模 $4$ 环的极大理想由 $2$ 生成，幂零指数为 $2$，故有三个理想和两个单位。$\mathbb F_3[t]/(t^3)$ 的极大理想由 $t$ 生成，指数为 $3$，故有四个理想和 $3^2(3-1)=18$ 个单位。直积共有 $3\cdot4=12$ 个理想；直积中的元素可逆恰当且仅当两个分量可逆，因此单位数为 $2\cdot18=36$。

</div>
