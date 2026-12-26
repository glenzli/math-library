# 习题解答

## 第一章　首一方程何时给出有限 étale 态射

<div data-mb-solution="fec-cubic-branch-answer" data-mb-for="fec-cubic-branch">

**解答 1.1。** 由首一关系，$1,t,t^2$ 是 $k[z]$-模基。在 $z=0$ 上，几何纤维的环由 $T^3=0$ 给出，$0$ 是三重根。倒置 $z$ 后，$t^3=z$ 是单位，所以 $t$ 也是单位，其逆为 $t^2/z$。导数 $3t^2$ 可逆，因为 $k$ 的特征不等于三。定理 1.2 给出 étale 性，原模基换底后仍为基，所以新态射有限。

</div>

<div data-mb-solution="fec-square-base-changes-answer" data-mb-for="fec-square-base-changes">

**解答 1.2。** 导数是 $2t$，其逆为 $t/(2u)$，因为两者之积是 $t^2/u=1$。换底到 $\mathbb Q$ 得到 $\mathbb Q[T]/(T^2-2)=\mathbb Q(\sqrt2)$。确实，若一个最简分数 $m/n$ 的平方为 $2$，等式 $m^2=2n^2$ 会使 $m,n$ 都为偶数。因此这是一个二次域扩张，它的谱有唯一一点，剩余域为 $\mathbb Q(\sqrt2)$，并无 $\mathbb Q$-值点。换到底域 $\mathbb C$ 后，两个根 $\sqrt2,-\sqrt2$ 互异，中国剩余定理给出 $\mathbb C\times\mathbb C$，相应的两个点均为 $\mathbb C$-值点。

</div>

<div data-mb-solution="fec-inseparable-lifts-answer" data-mb-for="fec-inseparable-lifts">

**解答 1.3。** 因为 $T^p-1$ 首一且次数为 $p$，模基为 $1,t,\ldots,t^{p-1}$，秩为 $p$。在 $k[\epsilon]/(\epsilon^2)$ 中，$(1+\epsilon)^p=1+p\epsilon=1$，所以 $1$ 与 $1+\epsilon$ 都是根且互异。两者模 $\epsilon$ 后同为 $1$，故同一个约化映射有两份提升。它不形式 étale，虽有有限自由的模结构，也不 étale。

</div>

<div data-mb-solution="fec-explicit-square-zero-answer" data-mb-for="fec-explicit-square-zero">

**解答 1.4。** $4+\epsilon$ 为单位，所以所给的 $A\to C$ 定义成立。模 $\epsilon$ 后为 $2$ 的任何提升可写成 $2+b\epsilon$，平方为 $4+4b\epsilon$，与 $4+\epsilon$ 相等要求 $b=1/4$。同样，$(-2+b\epsilon)^2=4-4b\epsilon$，所以从 $-2$ 提升必须用 $b=-1/4$。两解分别为 $2+\epsilon/4$ 和 $-2-\epsilon/4$。每种约化值对应的系数 $b$ 都被唯一确定。

</div>

<div data-mb-solution="fec-characteristic-fibers-answer" data-mb-for="fec-characteristic-fibers">

**解答 1.5。** 在 $\mathbb F_2$ 中，$T^3-T=T(T-1)^2$。$T$ 与 $(T-1)^2$ 生成的理想互素，故商环是 $\mathbb F_2\times\mathbb F_2[T]/((T-1)^2)$。根 $1$ 重复，这个换底非 étale。在 $\mathbb F_3$ 中，分解为 $T(T-1)(T+1)$，三个根为 $0,1,-1$，两两不同。导数 $3T^2-1=-1$ 是单位，环为 $\mathbb F_3^3$，并且 étale。回到 $\mathbb Z[1/2]$，这三个一次因子两两相差单位 $1$ 或 $2$，所以中国剩余定理得到 $\mathbb Z[1/2]^3$，其谱是三份 $\operatorname{Spec}\mathbb Z[1/2]$ 各自以恒等态射覆盖底。

</div>

## 第二章　在平方覆盖的重叠上检验下降

<div data-mb-solution="fec-square-pullbacks-answer" data-mb-for="fec-square-pullbacks">

**解答 2.1。** 沿第一投影，$t+t^{-1}$ 的拉回是 $(t+t^{-1},t+t^{-1})$。沿第二投影则为 $(t+t^{-1},-t-t^{-1})$。因为 $k$ 特征不等于二且 $t+t^{-1}$ 非零，两者不同，不能下降。$t^2+t^{-4}$ 在 $t\mapsto-t$ 下不变，两个拉回均为 $(t^2+t^{-4},t^2+t^{-4})$，且它由底上的 $z+z^{-2}$ 拉回得到。

</div>

<div data-mb-solution="fec-cubic-overlap-answer" data-mb-for="fec-cubic-overlap">

**解答 2.2。** 记 $A=\mathbb C[z,z^{-1}]$、$B=\mathbb C[t,t^{-1}]$。$B$ 可写成 $A[T]/(T^3-z)$，因为在商中 $T$ 已可逆。导数 $3t^2$ 是单位，所以这是秩三的有限 étale 覆盖。重叠的环是

$$
B\otimes_A B \simeq B[s,s^{-1}]/(s^3-t^3).
$$

因子 $s-t,s-\omega t,s-\omega^2t$ 的任意两者相差非零复数乘上单位 $t$，所以它们生成的理想两两互素。中国剩余定理给出按 $s=t,\omega t,\omega^2t$ 排列的三份 $B$。两投影分别送 $b(t)$ 到 $(b(t),b(t),b(t))$ 与 $(b(t),b(\omega t),b(\omega^2t))$。因此等化条件就是 $b(\omega t)=b(t)$，比较系数得每个非零项的次数都为三的倍数。等化子为 $\mathbb C[t^3,t^{-3}]$，即 $A$ 的像。

</div>

<div data-mb-solution="fec-parity-of-base-change-answer" data-mb-for="fec-parity-of-base-change">

**解答 2.3。** 设 $R=\mathbb C[w,w^{-1}]$。换底环为 $R[T]/(T^2-w^m)$。若 $m=2r$，因子 $T-w^r$ 与 $T+w^r$ 的差是单位 $2w^r$，所以该环是 $R\times R$。若 $m=2r+1$，在换底环中令 $a=T/w^r$，则 $a^2=w$，$a$ 为单位，且 $T=a^{2r+1}$。由此得到与 Laurent 多项式环 $\mathbb C[a,a^{-1}]$ 的同构。反向代入 $w=a^2,\ T=a^{2r+1}$ 当然满足原关系，并返回 $a$，故两方向互逆。因此总空间连通。若有截面，就会在 $R$ 中找到 $b$ 使 $b^2=w^{2r+1}$，这与最低 Laurent 指数在平方时为偶数矛盾。

</div>

<div data-mb-solution="fec-zariski-equalizer-answer" data-mb-for="fec-zariski-equalizer">

**解答 2.4。** $z$ 和 $z-1$ 生成单位理想，所以两主开集覆盖整个谱。重叠是 $D(z(z-1))$，坐标环是 $\mathbb Q[z,1/(z(z-1))]$，可以嵌入 $\mathbb Q(z)$。两份函数相容，就在这个分式域中得到

$$
\frac{a(z)}{z^m}=\frac{b(z)}{(z-1)^n}
\qquad(a,b\in\mathbb Q[z],\ m,n\ge0).
$$

交叉相乘给 $(z-1)^n a=z^m b$。因为 $z^m$ 与 $(z-1)^n$ 互素，$z^m$ 整除 $a$，所以共同的函数实际上属于 $\mathbb Q[z]$。反过来该多项式限制到两个开集上得到原函数，且由于各局部化都嵌入同一分式域，这个多项式唯一。

</div>

<div data-mb-solution="fec-characteristic-two-overlap-answer" data-mb-for="fec-characteristic-two-overlap">

**解答 2.5。** 重叠的环仍可写成 $B[s,s^{-1}]/(s^2-t^2)$。但在特征二，$s^2-t^2=(s-t)^2$。令 $\epsilon=s-t$，得到 $B[\epsilon]/(\epsilon^2)$，其中 $s=t+\epsilon$ 已是单位。该环有非零幂零元 $\epsilon$，而 $B\times B$ 约化，所以它不能分裂成两份 $B$。两个投影的环同态分别把 $t$ 送到 $t$ 与 $t+\epsilon$。

对任意整数 $j$，有 $(t+\epsilon)^j=t^j+j t^{j-1}\epsilon$。对非负 $j$ 使用二项式公式，对负 $j$ 则先用 $(t+\epsilon)^{-1}=t^{-1}-t^{-2}\epsilon$，再取正整数幂。因此 $b(t+\epsilon)=b(t)$ 等价于 $b(t)=\sum_j b_jt^j$ 的每个奇次数系数都为零，因为 $\epsilon$ 的系数是 $\sum_j j b_jt^{j-1}$，各指数互不相同。故函数等化子仍为 $k[t^2,t^{-2}]$。本例导数 $2t=0$，所以这个函数等化子等式也能在非 étale 的情形成立。

</div>
