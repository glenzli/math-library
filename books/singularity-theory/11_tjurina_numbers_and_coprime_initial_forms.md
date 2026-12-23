# 第十一章　除掉定义方程以后，临界点的长度少了多少

上一章只模掉了偏导数。若所关心的是曲线本身，我们还有原方程 $f=0$：同一条曲线的方程可以乘一个处处可逆的因子，偏导数那一组式子却会改变。把 $f$ 与偏导数一起除掉，就得到在这种换方程下仍保留的 Tjurina 数。本章给出一组足以用最低次项算出整个偏导商的条件，最后用一项高次扰动做出两个长度不同的例子。

## 11.1 多模掉原方程，少了一个理想

仍取复数形式幂级数环 $S$，定义
$$
T_f=S/(f,J_f),\qquad \tau(f)=\dim_{\mathbb C}T_f .
$$
若 $A_f=S/J_f$ 有限维，记 $[f]$ 为 $f$ 在 $A_f$ 的像，则 $T_f=A_f/([f])$，所以 $\tau\le\mu$。

**命题 11.1。** Tjurina 商在形式坐标变换和把 $f$ 乘单位的操作下保持同构。若 $\mu<\infty$，则 $\tau=\mu$ 当且仅当 $f\in J_f$。特别地，若 $f$ 是正权的加权齐次多项式，且 $\mu<\infty$，则 $\tau=\mu$。

**证明。** 换坐标时由命题 10.1 的理想等式，再注意 $f$ 也随代入变成 $f\circ\Phi$，得到同构。若 $u$ 是单位，则 $(uf)=(f)$，而 $\partial_i(uf)=u\partial_i f+f\partial_i u$，故在模掉 $f$ 后，新旧两组偏导理想相同；因此 $(uf,J_{uf})=(f,J_f)$。有限维空间取商不减维数当且仅当被除掉的理想为零，即 $[f]=0$。最后，若变量权为正整数 $w_i$、每一单项式的总权为 $D>0$，则逐项求导给
$$
D f=\sum_i w_i x_i\partial_i f.
$$
可除以非零整数 $D$，故 $f$ 本已在偏导理想里。$\square$

## 11.2 最低次项互素时，能直接算出基

对非零幂级数，$\operatorname{ord}$ 记最低总次数，$\operatorname{in}$ 记其中最低次的齐次部分，并取 $\operatorname{ord}0=\infty$。

**引理 11.2。** 若 $g,h\in\mathbb C[[x,y]]$ 满足 $\operatorname{in}g=x^p,\ \operatorname{in}h=y^q$（$p,q\ge1$），则商 $S/(g,h)$ 以
$$
x^i y^j,\qquad 0\le i<p,\quad 0\le j<q
\tag{11.1}
$$
为基，且 $\mathfrak m^{p+q-1}\subseteq(g,h)$。

**证明。** 先证任何非零 $w=Ag+Bh$ 的最低次项属于 $(x^p,y^q)$。若 $\min(\operatorname{ord} A+p,\operatorname{ord} B+q)<\operatorname{ord}w$，两项的最低次数必相同并相消。写它们的抵消式为
$$
(\operatorname{in}A)x^p+(\operatorname{in}B)y^q=0 .
$$
由于 $x^p,y^q$ 在多项式环互素，存在一个齐次多项式 $C$ 使 $\operatorname{in}A=Cy^q$、$\operatorname{in}B=-Cx^p$。把 $(A,B)$ 换成 $(A-Ch,B+Cg)$，$w$ 不变，而两项的最低次数均上升。反复做这一步在至多 $\operatorname{ord}w$ 阶停下，得到的最低次项来自 $x^p,y^q$ 的齐次倍式。于是 (11.1) 的任何非零有限线性组合都不在理想里，因为其最低次只由既不被 $x^p$ 又不被 $y^q$ 整除的单项式构成。这证得独立。

为证张成，可逐次处理每一个次数：对该次数中能被 $x^p$ 或 $y^q$ 整除的项，减去相同系数的单项式乘 $g$ 或 $h$，同次项被消去，只留下高次修正；对不能如此整除的项，保存在余式中。这些余式至多出现于 $p+q-2$ 次。随着处理次数增大，加到 $g,h$ 上的系数阶数分别趋于无穷，在形式幂级数中确实收敛。最后的余式是 (11.1) 的线性组合；如果起始阶数至少 $p+q-1$，就没有余式。这同时给出张成与所需的幂理想包含。$\square$

## 11.3 一个比 Milnor 数恰少一的例子

**例题 11.3。** 取 $f=x^5+y^5+\lambda x^3y^3$，其中 $\lambda\ne0$。求 $\mu,\tau$。

**解。** $\partial_xf,\partial_yf$ 分别除以 $5$ 后的最低项为 $x^4,y^4$。引理 11.2 给 $16$ 个基单项式，且 $\mathfrak m^7\subset J_f$。在 Jacobian 商中，以 $x,y$ 分别乘两个偏导得 $[x^5]=[y^5]=-\frac{3\lambda}{5}[x^3y^3]$，故
$$
[f]=-\tfrac{\lambda}{5}[x^3y^3]\ne0 .
$$
最后一个单项式是基的一员，但含它的任何正次数倍数都在 $\mathfrak m^7$ 中，故 $([f])$ 只是一维。于是 $\mu=16$，$\tau=15$。高次项不改变此处偏导商的维数，却让原方程在偏导商中变成一个可见的非零方向。

## 练习

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 给 $x^{k-1}+xy^2$（$k\ge4$）选取一组正整数权，写出 Euler 恒等式，并求 $\mu,\tau$。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 对 $f=y^2+x^3+x^4$，直接求 $\mu,\tau$；再用一个形式坐标变换解释为何与 $y^2+x^3$ 相同。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 对 $f=x^5+y^6+\lambda x^3y^4$、$\lambda\ne0$，求 $\mu,\tau$。要求指出 $[f]$ 在 Jacobian 商中的具体系数，以及它生成的理想的维数。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 若 $g=x^2,\ h=x^2+y^3$，只由最低次项生成的理想是什么？实际的商长是多少？解释引理 11.2 的互素条件在此为何确实有用。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对例 11.3 的 $f$，令 $g=(1+x)f$。证明 $J_g$ 与 $J_f$ 不同，但其 Tjurina 理想完全相同。不要由理想不同直接推断两个 Milnor 数是否相同。

</div>
