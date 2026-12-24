# 第六十章　完备乘积的截面与 Fubini 可测版本

完备化允许我们将整体零测集中的任意复杂子集纳入测度理论。其代价是这种新增集合可能存在不可测的个别截面。为了仍然可靠地使用累次积分，我们需要找到原乘积域中与新增函数几乎处处相等的版本，然后将整体零集转为关于截面的几乎处处零集。本章将逐项核对这里的量词和可测空间。

## 60.1 完备可测函数具有原域可测版本

设 $(Z,\mathcal D,\lambda)$ 为测度空间，$(Z,\overline{\mathcal D},\bar\lambda)$ 是其完备化。若扩展实函数 $f$ 对 $\overline{\mathcal D}$ 可测，则对每个有理数 $q$，集合 $\{f>q\}$ 都有原域内的可测代表 $A_q$，与它只相差一个原可测零集 $N_q$ 内的集合。令

$$
N=\bigcup_{q\in\mathbb Q}N_q,\qquad
g(z)=\sup\{q\in\mathbb Q:z\in A_q\},
$$

其中空集的上确界约定为 $-\infty$。由于对任意实数 $r$，

$$
\{g>r\}=\bigcup_{\substack{q\in\mathbb Q\\q>r}}A_q,
$$

所以 $g$ 对原 $\mathcal D$ 可测。又在 $Z\setminus N$，所有有理上水平集同时与 $f$ 的相同，故 $g=f$。$N$ 是一个原可测零集。若 $f\ge0$，将 $g$ 换为 $\max(g,0)$ 便为非负原可测版本；若 $f$ 可积，可令版本在原可测零集合 $\{|g|=\infty\}$ 上取零，从而得到实值可积版本。积分在完备化下不因选取版本而改变。

这里可数的有理水平集是关键：它保证所有水平集的异常集合能被一个原域可测零集同时覆盖。

## 60.2 零集的几乎处处零截面

在 [第五十九章](59_measure_completion_and_products_of_complete_spaces.md) 的 $\sigma$ 有限因子中，记 $\lambda=\mu\otimes\nu$，其完备化为 $\bar\lambda$。对任意 $N\in\mathcal A\otimes\mathcal B$ 且 $\lambda(N)=0$，每个截面 $N_x=\{y:(x,y)\in N\}$ 都在 $\mathcal B$ 内，且由 Tonelli，

$$
\int_X\nu(N_x)\,d\mu(x)=\lambda(N)=0.
$$

函数 $x\mapsto\nu(N_x)$ 非负且 $\mathcal A$ 可测，故它几乎处处为零。令 $A_0=\{x:\nu(N_x)>0\}$，则 $A_0\in\mathcal A$ 且 $\mu(A_0)=0$。因此对于 $x\notin A_0$，任意 $N_x$ 的子集都在 $\bar{\mathcal B}$ 内且零测。交换两因子也有同样的结论，但两个例外集合属于不同的底空间。

若 $f$ 对 $\overline{\mathcal A\otimes\mathcal B}$ 可测，取 60.1 构造的原乘积可测版本 $g$，使 $f=g$ 在原乘积零集 $N$ 之外。于是对所有 $x\notin A_0$，$f_x$ 与 $g_x$ 只在 $N_x$ 内有差异，因而 $f_x$ 对完备因子 $\bar{\mathcal B}$ 可测，且二者在该因子中几乎处处相等。若因子本来完备，这正是原域上的截面可测性。若因子不完备，则不能从一个零集的任意子集必可测来推出原域可测。

## 60.3 完备乘积的 Tonelli 与 Fubini

对非负的完备乘积可测 $f$，取非负原域版本 $g$。在例外集合 $A_0$ 外，

$$
\int_Y f_x\,d\bar\nu=\int_Y g_x\,d\nu.
$$

右边在全 $X$ 有 $\mathcal A$ 可测定义，因此可把左边只在好截面上定义的积分延拓成一个可测版本（例如在例外集合置零）。Tonelli 给

$$
\int f\,d\bar\lambda
=\int_X\left(\int_Y f_x\,d\bar\nu\right)d\bar\mu(x),
$$

其中括号内理解为上述几乎处处定义的可测版本。右侧允许为无穷。交换坐标亦然。

若 $f$ 在完备乘积下绝对可积，则由非负情形应用于 $|f|$ 得几乎所有 $x$ 的截面绝对可积，同时 $\int_Y f_x\,d\bar\nu$ 具有 $\bar\mu$ 可积版本。将正、负部的公式相减（复值函数则分实、虚部），得到完备乘积的 Fubini 等式。它使用的是几乎处处有定义的截面积分，而不是强制每个固定截面都可积。

## 60.4 两个不同的例外

在 $[0,1]^2$ 取非 Lebesgue 可测集合 $S$。设 $E=\{0\}\times S$，如上一章所证，它在完备乘积中可测且零测。$1_E$ 的截面对于每个 $x\ne0$ 都恒为零，但在 $x=0$ 处为 $1_S$，不可测；累次积分仅需要在例外零集外定义。

另一个例子是

$$
F=\{(x,x):x\in S\}.
$$

对角线是原乘积可测零集，所以 $F$ 同样在完备乘积中零测。这次每一个横、纵截面都是空集或单点，均可测。但 $F$ 并非 $\mathcal L\otimes\mathcal L$ 可测：对角映射 $d(x)=(x,x)$ 对原乘积域可测，因为对矩形 $A\times B$ 的逆像为 $A\cap B$，并由生成性质推广。然而 $d^{-1}(F)=S$ 不可测。这个例子还表明，全体截面的分别可测性并不足以推出原乘积可测性。

这两个例子不与 Fubini 矛盾。第一种问题来自异常截面，第二种来自整体的可测集合族比原乘积更大；几乎处处相等的原域版本在这两例中都可取零函数。

## 60.5 习题

<div data-mb-exercise="ch60-ex01">

用有理水平集构造原域可测版本 $g$，并证明 $g=f$ 除去一个原域可测零集。不允许直接假定新增集合已经原域可测。

</div>

<div data-mb-exercise="ch60-ex02">

设原乘积可测 $N$ 为零测集。证明存在 $A_0\in\mathcal A$ 零测，使任意 $x\notin A_0$ 时 $N_x$ 为 $\mathcal B$ 中零测集。若任取其子集，在什么集合族中必可测？

</div>

<div data-mb-exercise="ch60-ex03">

给定完备乘积可测而绝对可积的实函数 $f$，详细说明怎样用原域版本与非负 Tonelli 得到可积截面及 Fubini 等式。

</div>

<div data-mb-exercise="ch60-ex04">

对 $E=\{0\}\times S$ 的例子，分别检查固定横坐标截面及固定纵坐标截面。为什么可以选择累次积分的可测版本为零？

</div>

<div data-mb-exercise="ch60-ex05">

对角子集 $F=\{(x,x):x\in S\}$ 的所有截面均可测。用对角映射证明它不是原乘积可测集，并说明其完备化中的测度是多少。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
