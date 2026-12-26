# 习题解答

## 第一章

[返回本章习题](01_derivations_and_differential_field_extensions.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 对 $m\ge1$，从 $D(a)=Da$ 起用 $D(a^{m+1})=D(a^m)a+a^mDa$ 归纳，得 $D(a^m)=m a^{m-1}Da$。$m=0$ 时两边为零，因为 $D1=0$。若 $m=-n<0$，由倒数公式得
$$
D(a^{-n})=-a^{-2n}D(a^n)=-n a^{-n-1}Da.
$$
对各个情形除以 $a^m\ne0$，便有 $\operatorname{dlog}(a^m)=m\operatorname{dlog}(a)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 因 $D(x-c)=D(x-d)=1$，由 (1.3) 和整数幂公式，
$$
\operatorname{dlog}(f)=\frac{m}{x-c}-\frac{n}{x-d}.
$$
乘以 $x-c$ 后，在 $x=c$ 处第二项为零，因为 $c-d\ne0$，所得值为 $m$。乘以 $x-d$ 后，在 $x=d$ 处第一项为零，所得值为 $-n$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** $D(T+x)=T+1$，而 $D(T-x)=T-1$。由于 $T$ 超越，分母 $T-x$ 非零。商法则给
$$
D\!\left(\frac{T+x}{T-x}\right)
=\frac{(T+1)(T-x)-(T+x)(T-1)}{(T-x)^2}
=\frac{2T(1-x)}{(T-x)^2}.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 若 $u=0$，则 $x^2+1=0$。求导会给 $2x=0$，从而 $x=0$，又与 $x^2+1=0$ 矛盾。故 $u\ne0$。对 $u^2=x^2+1$ 求导给 $2u\,Du=2x$，所以 $Du=x/u$。若 $x+u=0$，则 $u^2=x^2$，与给定的平方关系矛盾。于是
$$
D(x+u)=1+x/u=(x+u)/u,\qquad
\operatorname{dlog}(x+u)=1/u.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 复系数多项式的每个系数都由实数和 $i$ 生成，所以 $L=K(i)$。复共轭固定 $K$ 却不固定 $i$，因此 $i\notin K$。它满足 $T^2+1$，故 $[L:K]=2$。例题 1.2 给出两边的常数域分别为 $\mathbb R$ 与 $\mathbb C$。新增的常数 $i$ 由 $T^2+1\in\mathbb R[T]$ 保证在旧常数域上代数，正是推论 1.4 所说的情形。

</div>

## 第二章

[返回本章习题](02_wronskians_and_linear_differential_equations.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 对导数逐行排列得
$$
W(1,x,x^2)=
\det\begin{pmatrix}1&x&x^2\\0&1&2x\\0&0&2\end{pmatrix}=2.
$$
第二组是第一组整体乘 $x$，因而由 (2.2)，$W(x,x^2,x^3)=2x^3$。两个行列式在特征零的 $k(x)$ 中均非零，且常数域为 $k$，所以两组都在 $k$ 上线性无关。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** (2.1) 在两列时给 $W(f,g)=fDg-gDf$。由商法则，这等于 $f^2 D(g/f)$。若 $g/f$ 为常数，$g$ 便是 $f$ 的常数倍。反过来，两个元素的非平凡常数关系 $\alpha f+\beta g=0$ 因 $f\ne0$ 而有 $\beta\ne0$，故 $g/f=-\alpha/\beta$ 为常数。第一对的比是 $2$，所以相关且 Wronskian 为零。第二对直接给
$$
W((x+1)^2,x^2)
=(x+1)^2\cdot2x-x^2\cdot2(x+1)
=2x(x+1)\ne0 .
$$
因此第二对在 $k$ 上无关。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $1$ 的一、二阶导数都为零。$x^3$ 的一、二阶导数为 $3x^2,6x$，且 $(2/x)3x^2=6x$，故也是解。对应 Wronskian 是 $3x^2$，其导数为 $6x$，等于 $(2/x)W$，与 (2.4) 一致。这个非零的 $W$ 在任何域扩张 $E$ 中仍非零，所以 $1,x^3$ 在 $C_E$ 上独立。由定理 2.4，解空间至多二维，故它们张成全部解。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 设方程为 $D^2y+a_1Dy+a_0y=0$。代入 $x$ 和 $x^2$ 分别得
$$
a_1+x a_0=0,\qquad 2+2x a_1+x^2a_0=0.
$$
第一个等式给 $a_1=-x a_0$。代入第二个等式可唯一得 $a_0=2/x^2$、$a_1=-2/x$，所以所求方程为 $D^2y-(2/x)Dy+(2/x^2)y=0$。$W(x,x^2)=x(2x)-x^2=x^2$，其导数为 $2x$。Abel 公式给 $a_1=-D W/W=-2/x$，与直接计算相同。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 以 $f_1,\ldots,f_m$ 和 $g_1,\ldots,g_m$ 表示两组基本解。它们都是同一 $C_E$-向量空间的基，故有唯一可逆矩阵 $M=(m_{ij})\in\operatorname{GL}_m(C_E)$ 满足 $g_j=\sum_i f_i m_{ij}$。所有 $m_{ij}$ 的导数为零，所以各阶求导仍使用同一个矩阵。$g$ 组的 Wronskian 矩阵正是 $f$ 组矩阵右乘 $M$，从而
$$
\frac{W(g_1,\ldots,g_m)}{W(f_1,\ldots,f_m)}=\det M\in C_E^\times.
$$
两个行列式非零。用 Abel 公式对分子和分母求导，两者的对数导数都等于 $-a_{m-1}$，故比的导数确为零。

</div>

## 第三章

[返回本章习题](03_first_order_picard_vessiot_extensions.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 若 $n a=\operatorname{dlog}(f)$，则
$$
n\widetilde a=\operatorname{dlog}(f)+n\operatorname{dlog}(b)
              =\operatorname{dlog}(f b^n).
$$
反过来，若 $n\widetilde a=\operatorname{dlog}(g)$，则 $na=\operatorname{dlog}(g b^{-n})$。所以两整数子群相同。置 $z=b y$，则
$$
D z=(D b)y+b D y
    =\bigl(\operatorname{dlog}(b)+a\bigr)z=\widetilde a z .
$$
$z\ne0$，且 $b,b^{-1}\in K$，故 $K(z)=K(y)$，常数域也相同。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 任意非零 $f\in C(x)$ 可写成 $x^j u/v$，$u(0)v(0)\ne0$。因此 $x\operatorname{dlog}(f)$ 在零点的值是整数 $j$。若 $n a=\operatorname{dlog}(f)$，则 $3n/4=j$，所以 $4$ 整除 $n$。反过来，$\operatorname{dlog}(x^3)=3/x=4a$，故 $\Gamma_a=4\mathbb Z$。由定理 3.2，取 $L=K(y)$、$y^4=x^3$，则 $L$ 是四次扩张。定理 3.3 给群 $\mu_4(C)$，固定域 $K$。在 $L$ 中令 $t=x/y$，则 $t^4=x^4/y^4=x$。又有 $y=x/t$，所以 $K(t)=K(y)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 若 $f=P/Q\ne0$，其对数导数为 $(P'Q-PQ')/(PQ)$。分子若非零，次数至多为 $\deg(PQ)-1$。若它等于 $n x$ 且 $n>0$，交叉相乘会给分子等于 $n x P Q$，其次数为 $\deg(PQ)+1$，矛盾。分子为零时也不可能等于 $nx\ne0$。因此 $\Gamma_x=\{0\}$，取 $L=K(T)$、$D T=x T$，$T$ 超越。微分 Galois 群由 $T\mapsto c T$（$c\in C^\times$）给出，固定域为 $K=C(x)$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 若有 $\sum_{j=0}^{m-1}a_j(T^m)T^j=0$，其中 $a_j(T^m)\in K(T^m)$，乘一个非零的共同多项式分母后得 $\sum_{j=0}^{m-1} P_j(T^m)T^j=0$，其中 $P_j\in K[X]$。第 $j$ 项的每个次数都等于 $j$ 模 $m$，不同 $j$ 的项不能相消。故所有 $P_j=0$，从而所有 $a_j=0$。另一方面，$T$ 是 $X^m-T^m\in K(T^m)[X]$ 的根，扩张次数至多为 $m$，所以这 $m$ 个无关元素组成基。

缩放 $T\mapsto cT$ 在 $c^m=1$ 时固定 $K(T^m)$，并在第 $j$ 个基向量上乘 $c^j$。若 $\sum_j a_j(T^m)T^j$ 被整个子群固定，则 $(c^j-1)a_j=0$ 对每个 $c$ 都成立。对 $1\le j<m$，$X^j-1$ 最多有 $j$ 个根，但 $X^m-1$ 在 $C$ 内有 $m$ 个互异根，所以有 $c$ 使 $a_j=0$。剩下的元素恰在 $K(T^m)$ 内。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 取 $D_+=(1/(2u))d/du$ 作用于 $\mathbb R(u)$，取 $D_-=-(1/(2v))d/dv$ 作用于 $\mathbb R(v)$。在交换域上，将导子乘一个域元素仍满足乘积律。这两个导子分别给 $D_+(u^2)=1$、$D_-(-v^2)=1$，故在指定嵌入下都延拓 $D x=1$。另外，
$$
D_+u=\frac{1}{2u}=\frac{u}{2x},\qquad
D_-v=-\frac{1}{2v}=\frac{v}{2x}.
$$
所以两扩张分别由一个非零解生成。乘法因子非零，两个导子的核与相应通常有理函数求导的核相同。例题 1.2 给出两边的常数域都为 $\mathbb R$。

假如有一个在 $K$ 上为恒等的微分同构，令 $w$ 为 $u$ 在 $\mathbb R(v)$ 中的像，则 $w^2=x=-v^2$。令 $z=w/v$，就有 $z^2=-1$。对该等式求导得 $2zD_-z=0$，而 $z\ne0$，故 $z$ 属于常数域 $\mathbb R$。这与 $z^2=-1$ 矛盾，所以两解域不微分同构。这里两个扩张都保留旧常数域，差别来自旧常数域里缺少 $-1$ 的平方根。这正好对应定理 3.2 的缩放步骤。

</div>
