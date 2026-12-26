# 第二章　用 Hasse 导数唯一展开有限阶算子

如果已知一个二阶算子对 $1,X,X^2$ 的值，可以先用乘法算子解释它在 $1$ 上的值，再用一阶 Hasse 导数解释它在 $X$ 上尚未解释的部分。最后，二阶 Hasse 导数在 $X^2$ 上恰给出 $1$，从而确定剩下的系数。这种逐次消元能否确定算子在更高次幂上的所有值，取决于有限阶的交换子条件。

## 2.1 少量单项式为什么足以检验等式

沿用[第一章](01_commutators_and_hasse_derivatives.md)的交换环 $A$、多项式环 $B=A[X_1,\ldots,X_n]$ 与阶滤过 $\mathcal D_r$。若 $D\in\mathcal D_r$ 在总次数至多 $r$ 的所有单项式上为零，我们要证明它在所有多项式上为零。

**引理 2.1（有限次数检验）。** 对 $r\ge0$，若 $D\in\mathcal D_r$ 且 $D(\mathbf X^\beta)=0$ 对所有 $|\beta|\le r$ 成立，则 $D=0$。

**证明。** 对 $r$ 归纳。阶零时 $D=M_{D(1)}$，而 $D(1)=0$。若 $r\ge1$，令 $E_j=[D,M_{X_j}]$。它属于 $\mathcal D_{r-1}$。当 $|\beta|\le r-1$ 时，
$$
 E_j(\mathbf X^\beta)=D(\mathbf X^{\beta+\mathbf e_j})-X_jD(\mathbf X^\beta)=0,
$$
因为两个单项式的总次数都至多为 $r$。归纳假设给每个 $E_j=0$。引理 1.2 的阶零情形表明 $D$ 现在只可能是一个乘法算子，它在 $1$ 上又为零，所以 $D=0$。$\square$

这个引理依赖事先知道阶数。若不知道，所有总次数至多 $r$ 的单项式也可能被非零算子 $\partial^{[(r+1,0,\ldots,0)]}$ 送到零。

## 2.2 三角消元给出标准形

**定理 2.2（Hasse 标准形）。** 对 $r\ge0$，任意 $D\in\mathcal D_r$ 唯一表示为
$$
 D=\sum_{|\alpha|\le r}M_{a_\alpha}\partial^{[\alpha]},
 \qquad a_\alpha\in B .
\tag{2.1}
$$
换言之，以左边乘法算子给出的 $B$-模结构下，$\mathcal D_r$ 的一组自由基是 $|\alpha|\le r$ 的 $\partial^{[\alpha]}$。非零算子的精确阶是其非零系数对应指标的最大总次数。

**证明。** 按 $|\beta|$ 递增，选出 $a_\beta$ 使 (2.1) 的右侧与 $D$ 在 $\mathbf X^\beta$ 上相等。由 (1.3)，当 $|\alpha|=|\beta|$ 时，$\partial^{[\alpha]}(\mathbf X^\beta)$ 只有在 $\alpha=\beta$ 时取 $1$，其余为零。更高次数的指标也给零。所以在选 $a_\beta$ 时，已由更低次数确定的项之外，唯一待定的贡献就是 $a_\beta$ 自身。取
$$
 a_\beta=D(\mathbf X^\beta)
      -\sum_{|\alpha|<|\beta|}a_\alpha\partial^{[\alpha]}(\mathbf X^\beta)
$$
便可，并且不会改变此前确定的任何值。新算子属于 $\mathcal D_r$，因为每项的阶至多 $r$。它与 $D$ 的差在所有总次数至多 $r$ 的单项式上为零，由引理 2.1 这个差为零。每一步的唯一性也证明整个展开唯一。

若非零算子的最高非零指标具有总次数 $s$，则展开本身给出阶至多 $s$。若阶至多 $s-1$，就会有一个所有指标总次数都低于 $s$ 的另一展开，违反唯一性。故阶恰为 $s$。$\square$

例如在 $A[X]$，若 $D$ 阶至多二，则三个系数依次为
$$
 a_0=D(1),\qquad a_1=D(X)-Xa_0,\qquad
 a_2=D(X^2)-X^2a_0-2Xa_1 .
$$
这里没有使用 $2$ 的逆，因此在特征二时，同一个公式仍然有效，而 $a_2$ 不会因通常二次求导为零而消失。

## 2.3 把截断 Taylor 展开当作一个对象

令 $P^r=B[T_1,\ldots,T_n]/(T_1,\ldots,T_n)^{r+1}$。这是一个 $B$-代数，作为 $B$-模以 $|\alpha|\le r$ 的 $\mathbf T^\alpha$ 为自由基。令 $j^r:B\to P^r$ 把 $f$ 送到 $f(\mathbf X+\mathbf T)$ 的截断类。这个映射是 $A$-代数同态，$P^r$ 中的 $B$-标量作用则来自原来的 $\mathbf X$，所以 $j^r$ 一般不为 $B$-线性。

**推论 2.3（主部的泛性质）。** 复合 $\Lambda\mapsto\Lambda\circ j^r$ 给出双射
$$
 \operatorname{Hom}_B(P^r,B)\ \longrightarrow\ \mathcal D_r .
$$

**证明。** 因为 $P^r$ 自由，$B$-线性映射 $\Lambda$ 由 $\mathbf T^\alpha$ 的像 $a_\alpha$ 唯一决定。用 (1.2) 展开，$\Lambda(j^r(f))$ 恰是 $\sum a_\alpha\partial^{[\alpha]}(f)$。到所求算子的一一对应就是定理 2.2。$\square$

这个 $P^r$ 可视为多项式环的 $r$ 阶主部。张量积 $B\otimes_A B$ 可以写为 $A[\mathbf X,\mathbf Y]$，其中两组变量分别来自两个因子。乘法映射 $B\otimes_A B\to B$ 把 $Y_j$ 送到 $X_j$，其核由 $Y_j-X_j$ 生成。令 $T_j=Y_j-X_j$ 后，除去核的 $(r+1)$ 次幂，得到的正是上述 $P^r$。这也说明截断的是两个位置之间的差的次数。一般主部的构造及出发点可见 [The Stacks Project，§10.133，主部泛性质与张量商刻画](https://stacks.math.columbia.edu/tag/09CH)。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在 $\mathbb F_3[X]$ 上设 $D$ 阶至多二，且 $D(1)=X$、$D(X)=X^2+1$、$D(X^2)=X^3+2X+2$。求它的 Hasse 标准形，并求 $D(X^3)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 取 $B=\mathbb Z[X,Y]$ 与 $r=2$。列出 $P^2$ 的 $B$-基，计算 $j^2(XY^2)$。若 $\Lambda$ 只提取 $T_1T_2$ 的系数，求 $(\Lambda\circ j^2)(XY^2)$ 及 $\Lambda\circ j^2$ 的阶。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在一变量多项式环中，直接作用于单项式证明 $\partial^{[i]}\partial^{[j]}=\binom{i+j}{i}\partial^{[i+j]}$。比较 $\partial^{[1]}\partial^{[2]}$ 在 $\mathbb Z[X]$ 与 $\mathbb F_3[X]$ 上的结果。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 用乘积公式把 $\partial^{[2]}M_{X^3}$ 写成 Hasse 标准形，并解释为什么在特征三时 $\partial^{[2]}$ 和 $M_{X^3}$ 互相交换。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 判断是否存在阶至多一的 $A$-线性算子 $D$ 满足 $D(1)=D(X)=0$、$D(X^2)=1$。再判断阶至多二时的存在性与唯一性，其中 $A$ 是任意非零交换有幺环。

</div>
