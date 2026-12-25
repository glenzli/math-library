# 第六十三章　从一个横向零点算到射影超曲面的陈数

前两章已经把射影空间切丛和超曲面法丛都写成了次数明确的丛。把它们代入乘积公式，确实可以得到一串 Chern 类；但若想算出具体的数，还缺一次积分：一份射影 Kähler 形式限制到曲面上，积分如何看出定义方程的次数？答案来自零集附近的同一个局部现象：$\log |t|^2$ 在 $t\ne0$ 时是调和的，但它在原点留下了一个恰好归一为 $1$ 的质量。

## 63.1　从 $\log |t|^2$ 取出一次零点

采用实坐标 $t=x+i y$，归一化为
$\mathcal D u=(i/2\pi)\partial\bar\partial u$；对光滑函数，这等于
$(\Delta u)/(4\pi)\,dx\wedge dy$。$\log |t|^2$ 在原点附近局部可积，可按分布微分理解。对光滑紧支撑函数 $\varphi$，在大圆与 $|t|=\varepsilon$ 间作 Green 第二恒等式。大圆上试验函数及其导数都为零，内圆的外法向为 $-\partial_r$，而 $\log|t|^2$ 的外法向导数为 $-2/\varepsilon$。于是
$$
 \int_{\mathbb C}\log |t|^2\,\Delta\varphi\,dx\,dy
   =\lim_{\varepsilon\downarrow0}
       \int_0^{2\pi}
         \left[-\varepsilon\log(\varepsilon^2)\,\partial_r\varphi
                           +2\varphi\right](\varepsilon e^{i\theta})\,d\theta
   =4\pi\varphi(0).
$$
这里第一项绝对值由常数乘 $\varepsilon|\log\varepsilon|$ 控制，余项按连续性趋于所写值。所以 $\mathcal D\log |t|^2$ 是原点质量为 $1$ 的点流。

在复 $n$ 维流形上，可将 $(1,1)$ 型流理解为能和光滑紧支撑 $(n-1,n-1)$ 试验形式配对的分布型形式。若 $X$ 是光滑闭超曲面，$[X]$ 表示将试验形式限制到 $X$ 后积分的流，其中用复定向。设 $M$ 是全纯 Hermitian 线丛，$s$ 是全纯截面，假设在每个零点处，$s$ 的局部全纯系数 $f$ 满足 $df\ne0$，其零集记为 $X$。若局部标架平方范数为 $H$，零点附近用 $t=f$ 作横向复坐标，则
$$
                  \log\|s\|^2=\log|t|^2+\log H .
$$
对 $\log|t|^2$ 应用上一段的一变量分布计算，再对其余坐标积分，得到 $[X]$：由于函数只依赖 $t$，二阶导数仅有横向分量，所配的正是试验形式中限制到 $t=0$ 后留下的切向部分。这个坐标计算可在局部紧支撑试验形式上逐片做。无零点的区域 $\log|f|^2$ 为局部全纯对数的实部倍数，混合导数为零。加上 $H$ 的项，即得此处需要的 **Poincaré–Lelong 公式（光滑简单零点）**：
$$
                        \mathcal D\log\|s\|^2=[X]-c_1(M,h).
\tag{63.1}
$$
左侧是全局定义的分布型形式，因为范数与标架的选择无关。这个证明用的是可取 $t=f$ 的光滑零点情形，不将任意奇异除子偷换成这种坐标。

## 63.2　用闭形式测试零集，读出次数

设 $Y$ 紧致，对任一光滑闭 $(n-1,n-1)$ 形式 $\eta$ 测试 (63.1)。左边是外微分的流（$\partial\bar\partial u=d\bar\partial u$）；对闭试验形式配对为零，这就是分布微分的分部积分定义。因此
$$
                       \int_X\eta|_X=\int_Y c_1(M,h)\wedge\eta .
\tag{63.2}
$$
特别取 $Y=\mathbb P^n$、$M=\mathcal O(d)$（$d\ge1$），截面由一个非零 $d$ 次齐次式给出，设其零集 $X$ 非空光滑。用标准度量，第一 Chern 形式为 $d\,\omega_{\mathrm{FS}}$；取 $\eta=\omega_{\mathrm{FS}}^{n-1}$ 为闭测试形式，由[第五十一章](51_canonical_bundle_and_fubini_study_form.md)的归一化得到
$$
                \int_X (\omega_{\mathrm{FS}}|_X)^{n-1}
                      =d\int_{\mathbb P^n}\omega_{\mathrm{FS}}^n=d .
\tag{63.3}
$$
$n=1$ 时左侧就是无重光滑零集的点数。对于下节的高维 $X$，这给出了幂次类的积分所需要的全部归一化。

## 63.3　总 Chern 类只需展开一个分式

现在取 $n\ge2$。令 $H$ 为 $[\omega_{\mathrm{FS}}]$ 的 de Rham 类，$h_X=H|_X$。由[第六十章](60_projective_euler_sequence_and_vector_fields.md)的 Euler 列和 [Whitney 乘积公式](62_chern_weil_forms_and_transgression.md)，
$$
              c(T\mathbb P^n)=(1+H)^{n+1}.
$$
因为[第五十二章](52_smooth_projective_hypersurfaces_and_adjunction.md)的法丛列给商线丛 $\mathcal O(d)|_X$，所以
$$
                         c(TX)=\frac{(1+h_X)^{n+1}}{1+d\,h_X}.
\tag{63.4}
$$
这里在 de Rham 上同调环中运算，$h_X$ 是二次类，除法取 $1/(1+d h_X)=1-dh_X+d^2h_X^2-\cdots$，超过 $X$ 实维 $2(n-1)$ 的项全部为零。因而当 $X$ 是 $\mathbb P^3$ 中的光滑 $d$ 次曲面，
$$
       c_1(TX)=(4-d)h_X,\qquad
       c_2(TX)=(6-4d+d^2)h_X^2,\qquad
       \int_X c_2(TX)=d(6-4d+d^2).
\tag{63.5}
$$
上同调类的积分指取任一代表形式积分，Stokes 保证它不依赖代表。四次曲面的 $c_1(TX)=0$，但二阶陈数是 $24$；只知道典范丛平凡，并不能读出这个数。将最高陈数再解释成拓扑 Euler 特征需要额外的定理，本章到微分形式和积分的计算为止。

## 习题

<div data-mb-exercise="ch63-ex01">

**练习 63.1。** 在一个横向坐标 $t$ 的邻域，令 $f=t^m u$，其中 $m\ge1$ 为整数、$u$ 全纯且处处非零。用本章的一变量计算说明 $\mathcal D\log|f|^2=m[\{t=0\}]$，并说明这只处理分支已经是一张光滑超曲面的情形。

</div>

<div data-mb-exercise="ch63-ex02">

**练习 63.2。** 若紧致复流形 $Y$ 上的全纯 Hermitian 线丛 $M$ 有一枚全局处处非零的全纯截面，证明 $c_1(M,h)$ 是恰当形式，并写出一枚全局原形式（可先写成复形式）。不对反方向作推断。

</div>

<div data-mb-exercise="ch63-ex03">

**练习 63.3。** 对光滑次数 $d$ 的平面曲线，用 (63.3)–(63.4) 算 $\int_C c_1(TC)$，与第五十七章的典范丛次数比较，明确说明符号为何相反。

</div>

<div data-mb-exercise="ch63-ex04">

**练习 63.4。** 设 $X\subset\mathbb P^4$ 是光滑五次超曲面。将 (63.4) 展开至三次，求 $c_1(TX),c_2(TX),c_3(TX)$，再求 $\int_X c_2(TX)\,h_X$ 和 $\int_X c_3(TX)$。

</div>

<div data-mb-exercise="ch63-ex05">

**练习 63.5。** 对光滑次数 $d$ 的 $X\subset\mathbb P^3$，求 $\int_X c_1(TX)^2$ 的一般公式。分别对 $d=2,3,4$ 列出 $\big(\int c_1^2,\int c_2\big)$。

</div>

[本章习题解答](SOLUTIONS.md#第六十三章)
