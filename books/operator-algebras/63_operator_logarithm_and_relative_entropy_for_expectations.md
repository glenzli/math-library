# 第六十三章　对数的不等式与保迹粗粒化的熵

条件期望会把原来的一些非交换细节消掉。要用熵测量这种变化，不能先把整个矩阵当成普通概率向量，因为不同密度的特征向量未必一致。本章先用二阶块正性证明算子逆和算子对数的估计，再用两套特征向量之间的重叠证明相对熵的非负性，并求保迹条件期望留下和抹去的两份贡献。

## 63.1　从二阶块矩阵读出逆与对数

**命题 63.1（含幺完全正映射下的逆不等式）。** 设 $\Phi:\mathcal A\to\mathcal B(H)$ 是含幺完全正映射，$\mathcal A$ 为含幺 $C^*$ 代数。若 $a\ge mI$、$m>0$，则
$$
\Phi(a^{-1})\ge\Phi(a)^{-1}.
\tag{63.1}
$$

**证明。** 由保正和保单位，$\Phi(a)\ge mI_H$，所以它正可逆。原块矩阵
$$
\begin{pmatrix}a&I\\I&a^{-1}\end{pmatrix}
=\begin{pmatrix}a^{1/2}\\a^{-1/2}\end{pmatrix}
 \begin{pmatrix}a^{1/2}&a^{-1/2}\end{pmatrix}
$$
为正。由二阶正性，其像也是正。对该像在向量 $(-\Phi(a)^{-1}\eta,\eta)$ 上取二次型，得到
$\langle\eta,(\Phi(a^{-1})-\Phi(a)^{-1})\eta\rangle\ge0$。
由任意 $\eta$ 得 (63.1)。这里只用二阶正性，没要求 $\Phi$ 保持乘积或逆。

**推论 63.2（算子对数的序与 Jensen 界）。** 对正可逆元 $a,b$，$a\le b$ 蕴含 $\log a\le\log b$。在命题 63.1 的条件下还有
$$
\Phi(\log a)\le\log\Phi(a).
\tag{63.2}
$$

**证明。** 先验证反序：若 $0<a\le b$（均正可逆），则 $a^{-1/2} b a^{-1/2}\ge I$，由函数演算，其逆不超过 $I$。再夹乘 $a^{-1/2}$ 得 $b^{-1}\le a^{-1}$。这也适用于 $a+tI$ 与 $b+tI$。

对任意正可逆元 $a$，可以写成范数收敛的积分
$$
\log a=\int_0^\infty\left(\frac{I}{1+t}-(a+tI)^{-1}\right)\,dt .
\tag{63.3}
$$
标量恒等式由直接积分得到；对谱位于 $[m,C]$ 的 $a$，在 $t=0$ 附近被积函数有共同界，在充分大的 $t$ 处每个谱值的差由常数乘 $(1+t)^{-2}$ 控制，因为分母为 $(1+t)(t+s)$、分子为 $s-1$。因此积分对谱上一致收敛，再用连续函数演算即可得到算子式。由反序对两个正元的积分逐项比较，得对数保序。再对 $a+tI$ 使用命题 63.1，并由 $\Phi$ 保单位，
$$
\Phi((a+tI)^{-1})\ge(\Phi(a)+tI_H)^{-1}.
$$
把它放入 (63.3) 的负号位置并积分，由 $\Phi$ 连续可移过范数积分，得到 (63.2)。这个推导没有将标量凹性直接用于不交换的算子。

## 63.2　从两份谱之间的重叠计算相对熵

本节以后在 $M_n(\mathbb C)$ 中工作，$\operatorname{Tr}$ 为未归一化迹，所有密度矩阵都严格正且迹为一。令
$$
D(a\Vert b)=\operatorname{Tr}(a(\log a-\log b)).
$$
其对数在矩阵谱上定义。这里只讨论严格正的有限矩阵情形，不引入零特征值时的扩展值约定。

**定理 63.3（Klein 不等式与相等条件）。** 若 $a,b$ 都是严格正密度矩阵，则 $D(a\Vert b)\ge0$，且等号当且仅当 $a=b$。

**证明。** 对任意严格正标量 $s,t$，$f(s)=s\log s$ 是严格凸函数，故 $f(s)-f(t)-f'(t)(s-t)\ge0$，等号当且仅当 $s=t$（$f''(s)=1/s>0$）。给两份特征分解 $a u_i=s_i u_i$、$b v_j=t_j v_j$，两套向量均为正交标准基。令 $w_{ij}=|\langle u_i,v_j\rangle|^2$。每项非负，各行与各列的和都为一，这是因为两套基都完备。因此逐项作加权和得
$$
\begin{aligned}
0&\le\sum_{ij}w_{ij}\bigl[f(s_i)-f(t_j)-f'(t_j)(s_i-t_j)\bigr]\\
&=\operatorname{Tr}\bigl(f(a)-f(b)-f'(b)(a-b)\bigr).
\end{aligned}
$$
最后一个等式中，混合项来自
$\operatorname{Tr}(f'(b)a)=\sum_{ij}w_{ij}f'(t_j)s_i$；
其余项按行列和消去多余的一层求和。代入 $f'(t)=1+\log t$，并利用 $\operatorname{Tr}a=\operatorname{Tr}b$，最末式就是 $D(a\Vert b)$。

若有等号，因为每个被加项非负，所以只要 $w_{ij}>0$ 就必有 $s_i=t_j$。对每个 $v_j$ 在 $u_i$ 基上的展开，出现非零系数的位置都满足这个等式，故 $a v_j=t_j v_j=bv_j$。基向量上相等使 $a=b$。反过来显然有等号。这也给出了不交换时的等号边界，不只是特征值分别相同。

## 63.3　参考密度固定时的精确熵分解

令 $N\subseteq M_n(\mathbb C)$ 为含幺星子代数，$E:M_n(\mathbb C)\to N$ 为保迹条件期望。根据[第五十八章](58_trace_preserving_expectations_in_finite_von_neumann_algebras.md)，这种条件期望存在且唯一，归一化和未归一化迹只差一个常数，保迹条件等价。

**命题 63.4（相对熵的期望分解）。** 若 $a,b$ 严格正且是密度矩阵，并且 $b\in N$，则
$$
D(a\Vert b)=D(a\Vert E(a))+D(E(a)\Vert b).
\tag{63.4}
$$
于是 $D(E(a)\Vert b)\le D(a\Vert b)$，等号当且仅当 $a\in N$。另外，若记熵 $S(a)=-\operatorname{Tr}(a\log a)$，则
$$
S(E(a))-S(a)=D(a\Vert E(a))\ge0 .
\tag{63.5}
$$

**证明。** 因 $a\ge mI$ 对某个 $m>0$ 成立，$E(a)\ge mI$ 且仍有迹一，所以其对数良定义。对 $c\in N$，由保迹和双模性质得
$\operatorname{Tr}(ac)=\operatorname{Tr}(E(ac))=\operatorname{Tr}(E(a)c)$。
而 $\log b,\log E(a)\in N$，将它们依次代入，便有
$$
\begin{aligned}
D(a\Vert b)-D(a\Vert E(a))
&=\operatorname{Tr}(a(\log E(a)-\log b))\\
&=\operatorname{Tr}(E(a)(\log E(a)-\log b))\\
&=D(E(a)\Vert b).
\end{aligned}
$$
由定理 63.3，第一项 $D(a\Vert E(a))$ 非负且为零恰当 $a=E(a)$。这就是 $a\in N$ 的条件。最后 $\operatorname{Tr}(a\log E(a))=\operatorname{Tr}(E(a)\log E(a))$，代入相对熵定义得 (63.5)。这里参考密度已经在期望的值域中，不能把 (63.4) 直接用于参考密度不被期望固定的情形。

## 习题

[查看本章题解](SOLUTIONS.md#第六十三章)

<div data-mb-exercise="ch63-ex01">

**练习 63.1（估计中的严格差）。** 在 $M_2(\mathbb C)$ 中取归一化迹作为到 $\mathbb C$ 的含幺完全正泛函 $\Phi$，取 $a=\operatorname{diag}(2,1/2)$。计算 (63.1) 和 (63.2) 两边的标量读数，确定它们是否取等。

</div>

<div data-mb-exercise="ch63-ex02">

**练习 63.2（沿投影方向改变谱）。** 给非零投影 $p$，令 $a=I$、$b=I+p$。分别计算 $a^{-1}-b^{-1}$ 与 $\log b-\log a$，说明为何两者都是正元，且在 $I-p$ 对应的方向上为零。

</div>

<div data-mb-exercise="ch63-ex03">

**练习 63.3（概率权重的有限例子）。** 在 $M_2(\mathbb C)$ 取严格正密度 $a=\operatorname{diag}(3/4,1/4)$、$b=I_2/2$。计算 $D(a\Vert b)$，并说明其严格正性。再计算 $D(b\Vert a)$，两者是否相同？

</div>

<div data-mb-exercise="ch63-ex04">

**练习 63.4（抹掉一个非对角系数）。** 取 $a=\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix}$、$b=\operatorname{diag}(2/3,1/3)$，令 $E$ 为保留对角的期望。分别计算 $D(a\Vert E(a))$、$D(E(a)\Vert b)$ 和 $D(a\Vert b)$，核对 (63.4)。

</div>

<div data-mb-exercise="ch63-ex05">

**练习 63.5（参考密度不固定时不能照搬）。** 仍取对角期望 $E$，令 $a=b=\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix}$。说明 (63.4) 右边的两个相对熵都严格正，而左边为零。这个反例否定的究竟是哪一个等式？

</div>
