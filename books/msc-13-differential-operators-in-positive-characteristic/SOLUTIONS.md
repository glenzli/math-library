# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** 对任意 $f\in\mathbb Z[X]$，因 $M_{X^2}$ 与 $M_f$ 交换，有 $[D,M_f]=M_{X^2}[\partial,M_f]=M_{X^2 f'}$。取 $f=X,X^2$，依次得到 $M_{X^2}$ 与 $M_{2X^3}$。所以每个交换子都是阶零，而第一个非零，证明 $D$ 恰为一阶。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** 二项式系数 $\binom22,\binom32,\binom42,\binom52$ 分别为 $1,3,6,10$，模 $2$ 后为 $1,1,0,0$。由 (1.3)，四个值依次是 $1,X,0,0$。第一个交换子为 $\partial^{[1]}$，再与 $M_X$ 作交换子得 $\partial^{[0]}=1$，故二阶确实不能降低。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** 按 (1.3) 取系数得到 $\binom31\binom42 X^{3-1}Y^{4-2}=18X^2Y^2$，在 $\mathbb F_3[X,Y]$ 中这是零。换成 $XY^2$，两项的二项式系数都是 $1$，故结果为 $1$。事实上与 $M_X$ 交换一次、再与 $M_Y$ 交换两次就得到恒等，依定理 1.3 阶恰为 $3$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 第一条交换子为
$$
 [D,M_X]=[\partial,M_X]+M_X[\partial^{[2]},M_X]=1+M_X\partial .
$$
恒等算子与所有乘法算子交换，故第二条交换子为 $[1+M_X\partial,M_X]=M_X$。它非零，所以 $D$ 的阶大于一。原定义的两项的阶分别为一与至多二，和的阶至多二，故精确阶为二。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 若 $D$ 阶至多一，则 $[D,M_f]$ 是乘法算子。作用于 $1$ 可读出其乘数 $D(f)-fD(1)$。令 $\delta(g)=D(g)-D(1)g$。于是
$$
 D(fg)-fD(g)=\delta(f)g,\qquad
 \delta(fg)=f\delta(g)+\delta(f)g .
$$
$\delta$ 还是 $A$-线性的，且 $\delta(1)=0$，故为 $A$-导子。任何这种分解的导子在 $1$ 上为零，所以乘法项唯一由 $D(1)$ 决定。反过来，导子与 $M_f$ 的交换子是 $M_{\delta(f)}$，而 $M_{D(1)}$ 和 $M_f$ 交换，故相加所得算子的阶至多一。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** 由三角公式，$a_0=D(1)=X$，$a_1=D(X)-Xa_0=1$，且
$$
 a_2=D(X^2)-X^2a_0-2Xa_1=2 .
$$
于是 $D=M_X+\partial+2\partial^{[2]}$。作用于 $X^3$ 时，$\partial(X^3)=3X^2=0$，$\partial^{[2]}(X^3)=3X=0$，只留下 $D(X^3)=X^4$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 基为 $1,T_1,T_2,T_1^2,T_1T_2,T_2^2$。展开 $(X+T_1)(Y+T_2)^2$ 并去掉总 $T$ 次数超过 $2$ 的项，得
$$
 j^2(XY^2)=XY^2+Y^2T_1+2XYT_2+2YT_1T_2+XT_2^2 .
$$
因此提取 $T_1T_2$ 的系数给 $2Y$。所取映射与 $j^2$ 复合为 $\partial^{[(1,1)]}$，由精确阶判据，阶为二。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 对 $m\ge i+j$，先施 $\partial^{[j]}$ 再施 $\partial^{[i]}$，在 $X^m$ 上得到系数 $\binom mj\binom{m-j}{i}$，乘以 $X^{m-i-j}$。这个整数系数等于 $\binom{i+j}{i}\binom{m}{i+j}$，例如可通过先选 $i+j$ 个再标其中 $i$ 个计数。两边为整系数恒等，因而可映入任意系数环。若 $m<i+j$，两侧在 $X^m$ 上均为零。于是所求等式在所有单项式上成立。$i=1,j=2$ 给 $3\partial^{[3]}$；在 $\mathbb Z[X]$ 上这是非零算子，在 $\mathbb F_3[X]$ 上为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 对 $X^3 f$ 使用 (1.4)，分别取 $X^3$ 的零、一、二阶 Hasse 导数，得到
$$
 \partial^{[2]}M_{X^3}
  =M_{X^3}\partial^{[2]}+M_{3X^2}\partial+M_{3X}.
$$
在特征三时，后两个乘法因子都为零，所以 $\partial^{[2]}M_{X^3}=M_{X^3}\partial^{[2]}$。这条交换性并不要求二阶算子本身为零。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** 由引理 2.1，阶至多一且在 $1,X$ 上为零的算子只能是零算子，所以不能再将 $X^2$ 送到 $1$。阶至多二时，$\partial^{[2]}$ 恰有三个指定值，证明存在。若另有一个符合条件，差算子在 $1,X,X^2$ 上为零、阶至多二，由同一引理得差为零，故唯一。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**解答 3.1。** $C_1=\mathbb F_3[X^3,Y^3]$。余数基可写成 $1,X,X^2,Y,XY,X^2Y,Y^2,XY^2,X^2Y^2$，所以 $B$ 在 $C_1$ 上秩九，$E_1\simeq M_9(C_1)$ 在 $C_1$ 上秩八十一。由 (3.2)，$E_1$ 在 $B$ 上的自由基按同一盒内的九个指标编号，所以秩九。$\partial^{[(2,2)]}$ 属于 $E_1$，并且由定理 1.3 恰为四阶，达到 $n(q-1)=4$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**解答 3.2。** 在基 $1,X$ 下，将像的坐标作列，有
$$
 M_X=\begin{pmatrix}0&X^2\\1&0\end{pmatrix},\qquad
 \partial=\begin{pmatrix}0&1\\0&0\end{pmatrix}
$$
的矩阵。于是 $\partial M_X=\operatorname{diag}(1,0)$，$M_X\partial=\operatorname{diag}(0,1)$。相减得 $\operatorname{diag}(1,-1)$，而在特征二有 $-1=1$，故为恒等算子。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**解答 3.3。** 当 $e=3$、$q=8$ 时，$4<8$，所以定理 3.1 给 $\partial^{[4]}\in E_3$。当 $e=2$，$X^4$ 已在 $C_2$ 中。若 $\partial^{[4]}$ 是 $C_2$-线性的，则它在 $X^4$ 上的值必须是 $X^4$ 乘它在 $1$ 上的值，即零。实际值为 $1$，所以不属于 $E_2$。较早的层都包含在 $E_2$，故第一次出现的层是 $E_3$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**解答 3.4。** $\partial^{[2]}$ 对 $1,X$ 都给零，对 $X^2$ 给 $1$。所以所求对角投影是 $M_{X^2}\partial^{[2]}$。普通导数将 $1,X,X^2$ 依次送到 $0,1,2X$，而 $2M_X\partial^{[2]}$ 只将 $X^2$ 送到 $2X$。故 $\partial-2M_X\partial^{[2]}$ 就是另一个矩阵单位。所有这些算子都在 $E_1$ 内，比较这三个基向量上的值足以说明算子相等。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**解答 3.5。** 系数导数满足乘积律，故 $D(b^p)=pb^{p-1}D(b)=0$ 对所有 $b\in B$ 成立。于是 $D(b^p f)=b^pD(f)$，所以它对 $B^p$ 线性。$D(u)=1$ 也说明 $u$ 不是 $k$ 中的 $p$ 次幂，所以 $k$ 确实不完美。若 $D$ 为 $k$-线性，必须有 $D(u\cdot1)=uD(1)=0$，矛盾。在一般 $k$ 上，$B^p=k^p[X^p]$，只在 $k$ 完美时才等于 $k[X^p]$。定理使用完美性来保证 $B^{p^e}$ 包含所有 $k$ 系数并与 $C_e$ 相等，否则仅有 $B^{p^e}$ 线性无法保证 $k$-线性。

</div>
