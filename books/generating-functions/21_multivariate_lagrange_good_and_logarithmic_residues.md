# 第二十一章　多个未知级数相互定义时，怎样直接取系数

一棵根树的分支如果没有类型区分，常能写成一个方程 $F=z\Phi(F)$，再用 Lagrange 反演直接读系数。但若红根只接蓝枝、蓝根又能接红枝，就会同时出现两个相互嵌套的级数。逐个把变量消掉通常会让对称结构变差。多元反演把它保留下来：每个方程各自贡献一个幂，所有变量间的交叉影响，恰好装进一个行列式。

## 21.1 形式换元怎样保持常数项

在 $\mathbb Q[[\boldsymbol u]]$ 中，记 $\boldsymbol u=(u_1,\ldots,u_d)$。必要时允许乘若干负次幂，得到形式 Laurent 级数；其中每个坐标上的指数都须有统一的整数下界。用 $\operatorname{CT}_{\boldsymbol u}$ 表示同时取全部变量的零次系数。设换元形如 $Z_i(\boldsymbol u)=u_i A_i(\boldsymbol u)$，每个 $A_i$ 的常数项非零。则 $\boldsymbol Z^{\boldsymbol\alpha}$ 是 $\boldsymbol u^{\boldsymbol\alpha}$ 乘一个普通形式单位级数，包括负整数 $\alpha_i$ 的情形。给定目标系数时，只有各坐标上都不超过目标指数、又不低于原下界的 $\boldsymbol\alpha$ 能贡献，因此一切换元在逐系数意义上都有限。

**引理 21.1（对数 Jacobian 常数项）。** 对任意这样的形式 Laurent 级数 $C$，

$$
\operatorname{CT}_{\boldsymbol z} C(\boldsymbol z)
=\operatorname{CT}_{\boldsymbol u}\!\left[
C(\boldsymbol Z(\boldsymbol u))
   \det\left(\frac{u_j}{Z_i(\boldsymbol u)}\frac{\partial Z_i}{\partial u_j}\right)_{i,j=1}^d\right].
$$

**证明。** 只需验证一个单项式 $C=\boldsymbol z^{\boldsymbol\alpha}$。为解释换元因子，将 $\mathrm d\log u_j$ 记为反对称楔积中的一个形式基向量，定义

$$
\mathrm d C=\sum_j\left(u_j\frac{\partial C}{\partial u_j}\right)\mathrm d\log u_j.
$$

把 $\mathrm d$ 按乘积律作用到形式微分中；两次微分为零，因为 Euler 微分算子彼此交换，而楔积换序取负。对任一顶次形式 $U(\boldsymbol u)\,\mathrm d\log u_1\wedge\cdots\wedge\mathrm d\log u_d$，将其常数项解释为 $\operatorname{CT}_{\boldsymbol u} U$。任何恰当顶次形式（即一个 $d-1$ 次形式的微分）的常数项为零：其系数是若干 Euler 微分的带符号和，而 $u_j\partial_{u_j}$ 在常数单项式上为零，也不能把其他单项式变成常数。

若 $\boldsymbol\alpha\ne\boldsymbol0$，取 $\alpha_j\ne0$。则 $\boldsymbol z^{\boldsymbol\alpha}\bigwedge_i\mathrm d\log z_i$ 是恰当形式：对 $\boldsymbol z^{\boldsymbol\alpha}$、去掉第 $j$ 个因子的楔积，除以 $\alpha_j$ 并补上正确的交替号，再微分，只有第 $j$ 项存留。换元与这次微分交换，因为对单项式满足乘法和链式法则，再逐系数延拓即可。并且 $\mathrm d\log Z_i=Z_i^{-1}\mathrm d Z_i$ 闭合，展开式的系数是题中矩阵的第 $i$ 行，故所有 $\mathrm d\log Z_i$ 的楔积恰产生所写行列式。换元后仍为恰当形式，所以右边常数项也为零。

若 $\boldsymbol\alpha=\boldsymbol0$，每行来自 $\mathrm d\log Z_i=\mathrm d\log u_i+A_i^{-1}\mathrm dA_i$。后一项所有系数的常数项为零，因此行列式的常数项为 $1$，与左边相合。这就证明对每项成立，逐系数相加完成证明。这里不需要给 $A_i(0)$ 选复对数，记号 $\mathrm d\log A_i$ 只表示 $A_i^{-1}\mathrm dA_i$。

## 21.2 Lagrange–Good 多元反演

令 $\Phi_1,\ldots,\Phi_d\in\mathbb Q[[\boldsymbol u]]$ 的常数项非零。考虑常数项为零的级数组 $\boldsymbol F(\boldsymbol z)$，使

$$
F_i=z_i\Phi_i(\boldsymbol F)\qquad(1\le i\le d).
$$

它存在且唯一：从全零开始反复代入，若两组输入在某个总次数以下相同，代入 $\Phi_i$ 后仍然如此，再乘 $z_i$ 便多一致一层。故逐总次数得到唯一极限。相同的理由适用于把右侧的 $z_i$ 换成任何无常数项的形式级数时。

**定理 21.2（Lagrange–Good 公式）。** 对任意 $H\in\mathbb Q[[\boldsymbol u]]$ 及非负整数向量 $\boldsymbol n$，

$$
[\boldsymbol z^{\boldsymbol n}]H(\boldsymbol F(\boldsymbol z))
=
[\boldsymbol u^{\boldsymbol n}]
 H(\boldsymbol u)\prod_{i=1}^d\Phi_i(\boldsymbol u)^{n_i}
 \det\left(\delta_{ij}-\frac{u_j}{\Phi_i(\boldsymbol u)}
                    \frac{\partial\Phi_i}{\partial u_j}(\boldsymbol u)\right)_{i,j=1}^d.
$$

**证明。** 取换元 $Z_i=u_i/\Phi_i(\boldsymbol u)$。由定义立刻有 $\boldsymbol Z(\boldsymbol F(\boldsymbol z))=\boldsymbol z$。反向，$\boldsymbol F(\boldsymbol Z(\boldsymbol u))$ 满足把前述方程的 $z_i$ 换成 $Z_i$ 后的固定点式；$\boldsymbol u$ 自己也满足。因此由逐总次数的唯一性，$\boldsymbol F(\boldsymbol Z(\boldsymbol u))=\boldsymbol u$。目标系数就是 $\operatorname{CT}_{\boldsymbol z}\boldsymbol z^{-\boldsymbol n}H(\boldsymbol F(\boldsymbol z))$。应用引理 21.1，该级数换元后为 $\boldsymbol u^{-\boldsymbol n}H(\boldsymbol u)\prod_i\Phi_i^{n_i}$。其行列式来自 $\mathrm d\log Z_i=\mathrm d\log u_i-\Phi_i^{-1}\mathrm d\Phi_i$，逐列写出便是所给公式。

行号 $i$ 说明哪一个方程被换元；列号 $j$ 说明向哪一个变量方向微分；这两个位置若随意互换会掩盖权重的来源。行列式整体可以转置而不变，但不能只转置某几个交叉项。

## 21.3 两个变量的一个可逆算例

取 $F_1=z_1(1+F_2)$、$F_2=z_2(1+F_1)$。这里其实可以直接解出

$$
F_1=\frac{z_1(1+z_2)}{1-z_1 z_2}.
$$

因此 $[z_1^3z_2^2]F_1=1$。若用反演，取 $H=u_1$，两行的交叉项给行列式 $1-u_1u_2/((1+u_1)(1+u_2))$。去掉 $H$ 的一个 $u_1$ 后要取 $[u_1^2u_2^2]$：主项 $(1+u_1)^2(1+u_2)^3$ 给 $3$；修正项给 $[u_1u_2](1+u_1)(1+u_2)^2=2$。恰有 $3-2=1$。忽略行列式，不只是没写出一个可有可无的因子，而会把竖向和横向枝之间重复出现的计数留下来。

原始来源：[Good，Generalizations to several variables of Lagrange's expansion](https://doi.org/10.1017/S0305004100034666)。本章取系数和换元全部在形式级数中进行。

## 习题

[本章习题解答](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 在 $d=1$ 时，用反演式中的 $1-u\Phi'(u)/\Phi(u)$ 恢复第七章的一元公式 $[z^n]H(F)=[u^{n-1}](H'\Phi^n)/n$，并单独处理 $n=0$。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取 $\Phi_1=(1+u_2)^a$、$\Phi_2=(1+u_1)^b$，其中 $a,b$ 为正整数。对 $m,n\ge1$、$k,\ell\ge0$，把 $[z_1^m z_2^n]F_1^kF_2^\ell$ 写成两组二项式的差。验算 $a=2,b=3,m=2,n=1,k=1,\ell=0$。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 令 $F_1=z_1(1+F_2)$、$F_2=z_2(1+F_2)^2$。用行列式的三角形状求 $[z_1 z_2^n]F_1$，再从 $F_2$ 的一元方程独立辨认这个数列。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 取 $Z_1=u_1/(1+u_2)$、$Z_2=u_2/(1+u_1)$，令 $C=(z_1z_2)^{-1}$。计算有、无 Jacobian 因子时的常数项，指出哪一个与原常数项相等。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 取 $\Phi_1=u_2,\Phi_2=1$，仍可解出 $F_1,F_2$。说明为什么这一组级数不能有普通形式幂级数的复合逆，并指出在定理中失去哪项假设。

</div>
