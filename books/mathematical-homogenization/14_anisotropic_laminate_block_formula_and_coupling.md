# 第十四章　各向异性层的有效系数，不能沿每个坐标各取一次平均

第二章中各层自身各向同性：穿过层的导率取调和平均，沿层的导率取算术平均。但若单层张量已有非对角项，施加沿层方向的温度坡度也可能引起穿层通量。各层这个耦合又不必同号。本章直接解单胞中的常法向通量，从同一组公式同时读出跨层、沿层和相互耦合的系数。

## 14.1 只让正确子跨层变化

设实对称、一致椭圆且有界的周期导率 $A$ 只依赖胞坐标 $y_1$。按第一轴（法向）与其余轴（切向）分块，写作
$$
A(y_1)=\begin{pmatrix} a(y_1)&b(y_1)^T\\ b(y_1)&C(y_1)\end{pmatrix}.
$$
记 $\langle\cdot\rangle$ 为沿一个周期取平均。给定宏观梯度 $p=(p_{\mathrm n},p_{\mathrm T})$，第四章的胞问题要求寻找周期正确子，使 $A(p+\nabla\chi)$ 的散度为零；有效通量则是该通量的平均。以下使用按 $A\nabla u$ 书写的通量，与把物理热流写成 $-A\nabla u$ 只差整体号，不改变有效系数。

若 $\chi$ 只依赖 $y_1$，通量的第一分量为
$$
q_{\mathrm n}=a(p_{\mathrm n}+\chi')+b^T p_{\mathrm T}.
$$
散度等于这一分量的导数，故在胞内应为常数。反过来，只要让它为常数，切向通量虽可随各层不同，却不引起散度：它只沿法向变化，散度取的是相应的切向导数。

## 14.2 解出常通量，写成有效分块

令
$$
\alpha=\langle a^{-1}\rangle,\qquad
\beta=\left\langle\frac b a\right\rangle,\qquad
\Gamma=\left\langle C-\frac{bb^T}{a}\right\rangle .
$$

**定理 14.1（各向异性层状有效张量）。** 以上模型的有效矩阵是
$$
A_{\rm hom}=
\begin{pmatrix}
\alpha^{-1}&\alpha^{-1}\beta^T\\
\alpha^{-1}\beta&\Gamma+\alpha^{-1}\beta\beta^T
\end{pmatrix}.
$$
相应能量为 $p^TA_{\rm hom}p=(p_{\mathrm n}+\beta^Tp_{\mathrm T})^2/\alpha+p_{\mathrm T}^T\Gamma p_{\mathrm T}$。

**证明。** 从第一分量解得 $\chi'=q_{\mathrm n}/a-(b/a)^T p_{\mathrm T}-p_{\mathrm n}$。周期性要求平均为零，从而 $q_{\mathrm n}=(p_{\mathrm n}+\beta^T p_{\mathrm T})/\alpha$。用该值构造的 $\chi'$ 有界、平均为零，故有一个周期原函数；减去平均即可按通常约定令正确子均值为零。通量散度为零，故它确实解胞问题；若还有另一正确子，差的胞方程以差本身测试，再用一致椭圆性，即得梯度差为零。

切向通量为
$$
b(p_{\mathrm n}+\chi')+C p_{\mathrm T}
=(b/a)q_{\mathrm n}+(C-bb^T/a)p_{\mathrm T}.
$$
平均后是 $\beta q_{\mathrm n}+\Gamma p_{\mathrm T}$，将所求常量代入得到矩阵。直接作二次型便得能量公式。$\Gamma$ 正定也可直接看出：对每个给定切向向量 $p_{\mathrm T}$，在一层内部把 $(r,p_{\mathrm T})^T A(r,p_{\mathrm T})$ 关于 $r$ 最小化，所得就是 $p_{\mathrm T}^T(C-bb^T/a)p_{\mathrm T}$，由一致椭圆性至少为固定正数乘 $|p_{\mathrm T}|^2$。

当 $b=0$ 时，法向由调和平均给出、切向由直接平均给出。一般却不能先平均 $A$ 再做分块：即便 $\beta=0$，各层仍通过正的 $bb^T/a$ 留下修正。举例说，在平面中等比例放入 $\bigl(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\bigr)$ 和 $\bigl(\begin{smallmatrix}2&-1\\-1&3\end{smallmatrix}\bigr)$，两者的平均切向系数是 $3$，有效切向系数却是 $5/2$。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 两种平面各向同性层导率为 $1$ 与 $4$，第一种占周期的 $1/4$。求法向、切向两种有效导率。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 核对末段的例子。若宏观梯度只沿切向，分别写出两层中的实际法向梯度和法向通量。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在平面中若每层矩阵的行列式都等于同一个正数 $D$，证明有效矩阵的行列式也为 $D$。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 若末段例子中正号层占 $3/4$，求有效张量。纯切向宏观梯度是否能引起非零平均法向通量？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 平面各向同性层改为沿单位法向 $n=(1,1)/\sqrt2$ 叠放。若法向调和均值为 $a_{\mathrm h}$，切向算术均值为 $a_{\mathrm a}$，把有效矩阵写回原坐标。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
