# 第五十一章　循环中心单代数：分裂问题为什么变成一个域范数方程

此前我们已经知道，中心单代数的矩阵外壳与 Brauer 类可以分开研究，满次数的内部子域能够使代数分裂。现在反过来从这样一个子域出发：给定一个循环 Galois 扩张，加入一个能实施其 Galois 生成元的非交换变量，并指定这个变量的一个高次幂属于底域，便得到一族特别可算的中心单代数。它是否在底域就已经分裂，不靠复杂的非交换消元，而恰好由一个域范数的取值条件决定。我们将直接构造乘法，证明中心性和单性，再从有限维线性算子反推这一必要充分条件。这种例子也是理解 Brauer 群与普通域乘法之间联系的一扇入口。

## 51.1 循环代数的基与乘法

设 $L/k$ 是有限循环 Galois 扩张，次数为 $n\ge1$，其 Galois 群由自同构 $\sigma$ 生成。给定 $a\in k^\times$，定义 $k$ 向量空间
$$
 A(a)=(L/k,\sigma,a)=\bigoplus_{i=0}^{n-1} L u^i
$$
并令
$$
 (l u^i)(m u^j)=l\sigma^i(m)a^{\lfloor(i+j)/n\rfloor}
                    u^{(i+j)\bmod n}.
$$
这里符号 $u^0$ 为单位方向；若 $n=1$，可把 $u$ 理解为标量 $a$。对 $n\ge2$，$u$ 是第一个非零次方向的形式基元，可以等价地把乘法写成
$$
 u l=\sigma(l)u,\qquad u^n=a.
$$
因为 $\sigma$ 的阶正好为 $n$，且 $a$ 由 $\sigma$ 固定，这两条规则相容。

**命题。** 上述定义给一个含幺结合 $k$ 代数，维数为 $n^2$，包含 $L$ 作为交换子域。

**证明。** 当 $i,j,h\in\{0,\ldots,n-1\}$ 时，计算
$[(l u^i)(m u^j)](z u^h)$ 与 $(l u^i)[(m u^j)(z u^h)]$。两者的 $L$ 系数都含 $l\sigma^i(m)\sigma^{i+j}(z)$；这是因为 $\sigma^{i+j}$ 与 $\sigma^{(i+j)\bmod n}$ 相同，且 $\sigma$ 固定 $a$。此外，两种括号中 $a$ 的总指数分别是
$$
 \left\lfloor\frac{i+j}{n}\right\rfloor+
 \left\lfloor\frac{(i+j)\bmod n+h}{n}\right\rfloor,\qquad
 \left\lfloor\frac{j+h}{n}\right\rfloor+
 \left\lfloor\frac{i+(j+h)\bmod n}{n}\right\rfloor .
$$
二者均等于 $\lfloor(i+j+h)/n\rfloor$，最后的 $u$ 指数也都为 $(i+j+h)\bmod n$。因此基单项上的乘法结合，再由双线性性对整个代数成立。$1_Lu^0$ 为单位，$L u^0$ 的乘法为 $L$ 的原乘法。每个方向为一份 $n$ 维 $k$ 空间，共有 $n$ 个方向，故维数 $n^2$。又因 $u^n=a\ne0$，$u$ 可逆，其逆元为 $a^{-1}u^{n-1}$。

## 51.2 中心性与单性

**定理。** 循环代数 $A(a)$ 是次数 $n$ 的中心单 $k$ 代数，且 $L$ 为其满次数内部子域。

**证明。** 若 $x=\sum_i l_i u^i$ 与全部 $m\in L$ 交换，则
$$
 0=xm-mx=\sum_i l_i(\sigma^i(m)-m)u^i .
$$
对每个 $i\ne0$，$\sigma^i$ 不是恒等自同构，存在 $m$ 使 $\sigma^i(m)-m\ne0$，由域无零因子和直和基得 $l_i=0$。因此 $L$ 在 $A(a)$ 中的中心化子恰为 $L$ 自身。再要求 $l\in L$ 与 $u$ 交换，则 $\sigma(l)=l$，Galois 不动域为 $k$，所以 $Z(A(a))=k$。次数一的情形当然同样成立。

为证单性，设 $I\ne0$ 是双侧理想，在其中选一个非零且非零 $u$ 系数最少的元素。乘某个 $u$ 的逆幂，把一个非零项移动到常数方向，再用非零 $L$ 系数的逆左乘，使常数项等于一。两次乘法都是可逆的，不改变非零项数。仍记所得元素为 $x=1+\sum_{i\ne0}l_i u^i$。若还有一个非零 $l_j$，选 $m\in L$ 使 $\sigma^j(m)\ne m$。则 $xm-mx\in I$ 非零，又常数项消失，非零项数严格少于 $x$，违反最小性。因此 $x=1$，从而 $I=A(a)$。结合中心计算，即为中心单代数。由 $\dim_k A(a)=n^2$ 且 $[L:k]=n$，$L$ 正好是满次数子域；[上一章的满次数子域分裂命题](50_splitting_degrees_and_real_division_algebras.md)给
$$
 A(a)\otimes_k L\simeq M_n(L).
$$
特别地，所有这些循环代数都在同一个扩张 $L$ 上分裂，但在底域 $k$ 上是否分裂仍依赖参数 $a$。

## 51.3 范数分裂判据

域范数在循环 Galois 扩张中可写为
$$
 N_{L/k}(b)=\prod_{i=0}^{n-1}\sigma^i(b)\in k .
$$
范数取值为底域，是因为 $\sigma$ 只循环置换这 $n$ 个因子。

**定理（范数判据）。** 循环代数 $A(a)$ 在底域 $k$ 上分裂，当且仅当
$$
 \boxed{a\in N_{L/k}(L^\times).}
$$

**证明。** 若 $a=N_{L/k}(b)$，在 $k$ 向量空间 $V=L$ 上，以 $m\in L$ 的左乘算子表示 $m$，以算子 $U:x\mapsto b\sigma(x)$ 表示 $u$。直接计算
$$
 Um(x)=b\sigma(mx)=\sigma(m)U(x),\qquad
 U^n(x)=b\sigma(b)\cdots\sigma^{n-1}(b)x=ax .
$$
所以这些算子满足循环代数乘法定义，具体地将 $l u^i$ 送到左乘 $l$ 后复合 $U^i$，每对基项的复合遵循原公式，从而给保单位的代数同态 $A(a)\to\operatorname{End}_k(L)$。由单性它是单射；两端维数均为 $n^2$，故为同构。于是 $A(a)$ 在底域分裂。

反向若 $A(a)$ 分裂，则 $A(a)\simeq\operatorname{End}_k(V)$，其中 $\dim_k V=n$。其内部子域 $L$ 通过代数作用使 $V$ 成为左 $L$ 向量空间，因为 $L$ 的非零元素都可逆。比较次数得 $\dim_L V=1$。选一个 $L$ 基向量 $v$，由 $u$ 的作用可写 $uv=bv$，其中 $b\in L^\times$（因为 $u$ 可逆）。由于 $um=\sigma(m)u$，有
$$
 u(mv)=\sigma(m)b v.
$$
所以将 $u$ 在 $v$ 上作用 $n$ 次得
$$
 av=u^n v=N_{L/k}(b)v.
$$
由于 $v\ne0$，得到 $a=N_{L/k}(b)$，证毕。

范数判据还揭示一个直接的参数改变：若 $a'=a N_{L/k}(b)$，则 $u'=bu$ 满足 $u'l=\sigma(l)u'$ 且 $(u')^n=a'$。各个 $(u')^i$ 只是原 $u^i$ 的非零 $L$ 系数倍，所以仍为原来的一组 $L$ 基。这就给 $A(a')\simeq A(a)$ 的明确同构。稍后我们将证明参数范数商群的全部 Brauer 类判据，而不只是这里的充分条件。

## 51.4 二次扩张下的四元数实例

设 $\operatorname{char}k\ne2$，$d\in k^\times$ 不是平方，$L=k(\sqrt d)$，$\sigma(\sqrt d)=-\sqrt d$。则循环代数维数为四，取 $i=\sqrt d,j=u$，关系为
$$
 i^2=d,\qquad j^2=a,\qquad ji=-ij.
$$
这是四元数代数 $(d,a)_k$。范数判据给它在 $k$ 上分裂当且仅当存在 $x,y\in k$ 满足 $x^2-dy^2=a$。否则它是除代数，因为中心单代数次数二，只有分裂矩阵型或次数二除代数型两种可能。

例如在 $k=\mathbb R,d=-1$ 时，范数为 $x^2+y^2$。非零参数 $a$ 可取正或负，正参数均由范数实现，给 $M_2(\mathbb R)$；负参数不是范数，给 Hamilton 四元数除代数（可重新缩放 $j$ 使其平方为 $-1$）。这个结论直接与第五十章的实 Brauer 群分类相符。

再看 $k=\mathbb Q,d=2,a=3$。若范数方程成立，清除分母后有互素的整数 $X,Y,Z$（$Z\ne0$）满足 $X^2-2Y^2=3Z^2$。若 $Z$ 为奇数，右边模八为三，左边可能余数来自 $X^2\bmod8\in\{0,1,4\}$ 与 $2Y^2\bmod8\in\{0,2\}$ 之差，不含三。故 $Z$ 偶；模四式又先迫使 $X$ 偶，再迫使 $Y$ 偶。这与三者无公因子矛盾。因此 $(2,3)_{\mathbb Q}$ 是一个次数二的除代数，虽在 $\mathbb Q(\sqrt2)$ 上分裂。

## 习题

<div data-mb-exercise="ch51-ex01">

当 $n=3$ 时，直接比较 $(l u^2)(m u^2)(z u)$ 的两种括号方式，化为同一个 $L u^2$ 中的元素。

</div>

<div data-mb-exercise="ch51-ex02">

对循环代数 $A(a)$，计算共轭 $u^i l u^{-i}$。为什么 $u^i$ 在 $1\le i<n$ 时不可能属于 $L$？中心化子计算给出什么结论？

</div>

<div data-mb-exercise="ch51-ex03">

令 $L=\mathbb Q(\sqrt2)$、$a=-1$。找一个 $b\in L^\times$ 使 $N(b)=a$，用 $1,\sqrt2$ 为 $\mathbb Q$ 基，写出代表 $i=\sqrt2$ 与 $j=u$ 的两个二阶矩阵，核对四元数关系。

</div>

<div data-mb-exercise="ch51-ex04">

证明 $(2,5)_{\mathbb Q}$ 不分裂。提示：可在清除分母后研究 $X^2-2Y^2=5Z^2$ 的模八与模四条件。

</div>

<div data-mb-exercise="ch51-ex05">

设 $n=4$ 且 $a\in k^\times$，证明 $A(a^4)$ 必分裂。为什么这并不意味着每个 $A(a)$ 都分裂？

</div>
