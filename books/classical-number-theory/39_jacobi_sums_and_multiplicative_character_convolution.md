# 第三十九章　Jacobi 和：两个乘法特征标相加时，怎样保留平方根抵消

Gauss 和用加法指数来读取乘法特征标，但还可以直接问两个域元素之间满足某个加法约束时，二者各自的乘法类型怎样分布。把其中一个元素写成另一元素的一减，便得到一份没有加法指数的有限和。它的模很难从逐项估算得到；正确做法是从两个 Gauss 和的乘积出发，按两变量的总和分组。只要这个总和非零，就可把两变量一起除以它，而内部的乘法信息正是要求的 Jacobi 和。总和为零的部分则由乘法正交性单独计算。这样的分组同时解释了正常平方根抵消与少数例外情况。

## 39.1 定义与 Gauss 乘积

设 $p$ 为奇素数，所有乘法特征标仍按[第37章的约定](37_finite_field_gauss_sums_and_quadratic_completion.md)在零处取值零，包括平凡特征标 $\mathbf 1$。对两个乘法特征标 $\chi,\eta$，定义
$$
 J(\chi,\eta)=\sum_{x\in\mathbb F_p}\chi(x)\eta(1-x).
$$
以 $x\mapsto1-x$ 换元可知它关于两个参数对称，取复共轭则同时将两个特征标取共轭。

**定理。** 若 $\chi\eta$ 非平凡，则
$$
 \tau(\chi)\tau(\eta)=J(\chi,\eta)\tau(\chi\eta).
$$
特别地，当 $\chi,\eta,\chi\eta$ 都非平凡时，$|J(\chi,\eta)|=\sqrt p$。

**证明。** 展开两个 Gauss 和，
$$
 \tau(\chi)\tau(\eta)=
 \sum_{x,y}\chi(x)\eta(y)\psi(x+y).
$$
令 $t=x+y$ 并按 $t$ 分组。若 $t=0$，则该组贡献为 $\eta(-1)\sum_x(\chi\eta)(x)=0$，因为积特征标非平凡。若 $t\ne0$，写 $x=tu$、$y=t(1-u)$，由乘法性可将该组化为
$$
 \psi(t)(\chi\eta)(t)\sum_u\chi(u)\eta(1-u)
 =\psi(t)(\chi\eta)(t)J(\chi,\eta).
$$
对 $t\ne0$ 求和即得式子。若三个特征标均非平凡，上一章的 Gauss 和模公式说明左边的模为 $p$，而 $\tau(\chi\eta)$ 的模为 $\sqrt p$；除以非零的后者便得结论。

## 39.2 例外值不允许一律使用平方根公式

若 $\eta=\bar\chi$ 且 $\chi$ 非平凡，此时积特征标为平凡，上一证明中总和零的部分不再消失。可以直接计算
$$
 J(\chi,\bar\chi)=\sum_{x\ne1}\chi\left(\frac{x}{1-x}\right)
 =\sum_{u\ne-1}\chi(u)=-\chi(-1).
$$
第一个等式来自 $x=1$ 的原项为零；第二个等式来自分式 $u=x/(1-x)$ 将 $\mathbb F_p\setminus\{1\}$ 双射到 $\mathbb F_p\setminus\{-1\}$，其逆为 $x=u/(1+u)$。最后用乘法正交性。这时 Jacobi 和的模是一个单位长度，而不是 $\sqrt p$。

若恰有一个参数为平凡特征标，另一个非平凡，则
$$
 J(\mathbf1,\eta)=\sum_{x\ne0}\eta(1-x)=\sum_{y\ne1}\eta(y)=-1.
$$
两个参数都平凡时，只有 $x=0,1$ 两项为零，故 $J(\mathbf1,\mathbf1)=p-2$。这些看似次要的常数项将在下一章的曲线计数中产生恰好的抵消，不能用粗略的模上界取代。

## 39.3 非零总和的卷积公式

令
$$
 C_{\chi,\eta}(t)=\sum_{x\in\mathbb F_p}\chi(x)\eta(t-x).
$$
对 $t\ne0$，替换 $x=tu$ 直接给
$$
 C_{\chi,\eta}(t)=(\chi\eta)(t)J(\chi,\eta).
$$
若 $t=0$，则
$$
 C_{\chi,\eta}(0)=\eta(-1)
 \begin{cases}p-1,&\chi\eta=\mathbf1,\\0,&\chi\eta\ne\mathbf1.\end{cases}
$$
这将乘法信息的加法卷积完整表达出来，包括容易被省略的零目标。

例如在模七的乘法群中，三是生成元，取 $\omega=\exp(2\pi i/3)$ 与 $\chi(3)=\omega$。这给出一个阶三的乘法特征标。逐个检查 $x=2,3,4,5,6$ 可得 $J(\chi,\chi)=2+3\omega^2$，平方模为
$$
 |2+3\omega^2|^2=4+9+6(\omega+\omega^2)=7 .
$$
此处 $\chi,\chi^2$ 均非平凡，确实属于定理的平方根情形。反之同一个特征标与其共轭的 Jacobi 和为负一，因为 $\chi(-1)=1$。即使都来自三次剩余，二者的抵消程度也有明显区别。

## 习题

<div data-mb-exercise="ch39-ex01">

若 $\chi$ 为二次特征标，分别在模五与模七下求 $J(\chi,\chi)$，并用少量逐项求和核对。

</div>

<div data-mb-exercise="ch39-ex02">

对例中的模七三次特征标，逐项列出非零的 $\chi(x)\chi(1-x)$，计算 $J(\chi,\chi)$ 和 $J(\chi^2,\chi^2)$，验证二者互为共轭。

</div>

<div data-mb-exercise="ch39-ex03">

在 $\mathbb F_{11}$ 中，列出 $J(\mathbf1,\mathbf1)$、$J(\mathbf1,\chi)$ 与 $J(\chi,\bar\chi)$（最后一个取 $\chi$ 为二次特征标）的值。

</div>

<div data-mb-exercise="ch39-ex04">

设 $\chi$ 为非平凡乘法特征标，证明对 $a\ne0$ 有 $\sum_x\chi(x)\bar\chi(x-a)=-1$。若 $a=0$，求相应的和。

</div>

<div data-mb-exercise="ch39-ex05">

在模七中使用例中的三次特征标，求 $C_{\chi,\bar\chi}(t)$ 对零与非零目标分别是多少，再检查将所有目标总和相加是否与原两个特征标的总和之积一致。

</div>
