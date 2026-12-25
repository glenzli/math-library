# 第一百四十一章　Ricci 平坦度量、典范丛 holonomy 与有限商

前面的 Calabi–Yau 型变形理论假设典范丛全纯平凡，而 Ricci 平坦 Kähler 度量要求第一陈类在实上同调中为零。这两个条件并不完全等价。本章使用 Calabi–Yau 定理的存在性部分及上一章的 Bochner 平行性，准确说明它们的关系；再给出一个显式的平坦有限商，其典范丛并非全纯平凡，从而区分局部曲率与全局 holonomy 的作用。

## 141.1　零实陈类与 Ricci 平坦度量

设 $X$ 为紧连通 Kähler 流形。延续第 104 章归一化，记 $\mathcal D=\frac{i}{2\pi}\partial\bar\partial$，对任意 Kähler 形式 $\omega$，归一化 Ricci 形式为
$$
                                 \rho_\omega=-\mathcal D\log\det g.
$$
它代表 $c_1(T^{1,0}X)=-c_1(K_X)$ 的实 de Rham 类，因为行列式丛的 Chern 曲率为切丛曲率的迹，且 $K_X=\det(T^{1,0}X)^*$。Ricci 平坦等价于 $\rho_\omega=0$（除以正常数不会改变零条件）。所以存在 Ricci 平坦度量必推出 $c_1(X)=0$ 在实上同调中成立。

反向，若实第一陈类为零，则对任意给定 Kähler 形式 $\omega$，$\rho_\omega$ 是实 $d$ 恰当的 $(1,1)$ 型形式，由 $dd^c$ 引理存在实光滑函数 $F$ 使 $\rho_\omega=\mathcal D F$。要求同一 Kähler 类中的 $\omega_\varphi=\omega+\mathcal D\varphi$ 满足
$$
                         \omega_\varphi^n=C e^F\omega^n,\qquad
                      C=\frac{\int_X\omega^n}{\int_X e^F\omega^n}.
\tag{141.1}
$$
这是正体积形式的 Monge–Ampère 方程，且右端总质量恰为初始体积。此处使用第 104.3 节明确列为外部输入的 Calabi–Yau 存在性定理：在紧 Kähler 流形上任意这种光滑正体积形式可在给定 Kähler 类实现。由 Ricci 差公式
$$
                         \rho_{\omega_\varphi}
                             =\rho_\omega-\mathcal D\log(Ce^F)=0 .
$$
这得到存在性。唯一性也由第 104 章给出：若两个同类度量 Ricci 均为零，体积之比的对数为全纯调和函数，实且紧致连通迫使其为常数；总质量相同使比值为 $1$，Monge–Ampère 唯一性即给两度量相等。因此在任一个 Kähler 类中，存在唯一 Ricci 平坦代表的充要条件是 $c_1(X)=0$ 于实上同调。该结论并没有自动宣称整数陈类或典范丛的全纯同构类为零。

## 141.2　非零全纯顶次形式时的体积方程

若另有处处非零全纯顶次形式 $\Omega$，则 $K_X$ 本身全纯平凡，故 $c_1(X)=0$ 连整数意义也成立。定义正实体积形式 $V_\Omega=i^{n^2}\Omega\wedge\bar\Omega$，它在局部全纯坐标中为固定正常数乘 $|\rho(z)|^2$ 的实坐标体积，其中 $\Omega=\rho(z)dz_1\wedge\cdots\wedge dz_n$。这说明 $-\mathcal D\log V_\Omega$ 的局部密度表达式为零（因为 $\rho$ 无零全纯）。

因此在给定 Kähler 类内，令
$$
                         \omega_\varphi^n
                              =\frac{\int_X\omega^n}{\int_X V_\Omega}\,V_\Omega
\tag{141.2}
$$
就得到 Ricci 平坦度量。这也是 (141.1) 的一个直接版本，因为比值 $V_\Omega/\omega^n$ 的对数给 $\rho_\omega$ 的一个势。$\Omega$ 在得到的度量中具有常范数：在酉框架下，$|\Omega|^2$ 与 $V_\Omega/\omega_\varphi^n$ 仅差固定规范常数。由第 140.4 节，在紧 Ricci 平坦 Kähler 流形中的全纯顶次形式必为平行的，因此不只范数恒定，其全协变导数亦为零。特别地，选择不同的非零常数倍 $\Omega$，(141.2) 的右端因分子固定、分母和体积形式同时乘同一因子而不改变，得到的 Kähler 度量也不变。

## 141.3　典范丛平坦性与 holonomy

对任意 Ricci 平坦 Kähler 度量，典范丛的诱导 Chern 联络的曲率为
$$
                              iF_{K_X}=-2\pi\rho_\omega=0 .
$$
所以典范丛是一个平坦酉线丛。沿闭路平行传输给一个酉字符 $\chi:\pi_1(X)\to U(1)$（采用某一固定平行传输约定）；平坦性使它仅依赖闭路同伦类。

若 $\chi=1$，固定任一点典范纤维的单位向量，沿路径平行传输得到一个处处非零的典范截面，无路径依赖。这截面平行，故全纯，因此 $K_X$ 全纯平凡。反过来，若 $K_X$ 全纯平凡，选一个全局全纯非零截面，由第 140.4 节它平行；它的纤维值在每一个闭路传输下保持不变，而典范纤维为一维，故 $\chi=1$。因此在紧 Ricci 平坦 Kähler 流形上
$$
                  K_X\simeq\mathcal O_X\quad\Longleftrightarrow
                              \chi\text{ 为平凡字符}.
\tag{141.3}
$$
特别地若 $X$ 单连通且 $c_1(X)=0$ 于实上同调，则由 Ricci 平坦存在性及此论证，典范丛全纯平凡。

另一方面 Ricci 平坦 Kähler 度量的切丛整体 holonomy 位于 $U(n)$；在典范纤维的作用为该酉矩阵行列式的逆（取对偶顶次外幂）。由 (141.3)，全纯典范丛平凡等价于整体 holonomy 群包含于 $SU(n)$。即使典范丛不平凡，由平坦性，沿可缩闭路的典范传输仍为恒等，所以限制 holonomy（来自可缩闭路的子群）总包含于 $SU(n)$。不应将“限制 holonomy 包含于 $SU(n)$”误写成“整体 holonomy 必等于 $SU(n)$”：即使在全纯典范丛平凡的例子中，也可能总体为更小的群，例如平坦复环面的平凡 holonomy。

## 141.4　一个典范丛具有非平凡酉字符的紧平坦商

设两个平方椭圆环面的乘积
$$
                  T=(\mathbb C/(\mathbb Z+i\mathbb Z))^2
$$
带乘积平坦度量，定义全纯映射 $\sigma:T\to T$ 为
$$
                               \sigma(z,w)=(z+1/2,-w).
$$
它在商上良定义，因为实平移、取负均保持格的同余关系；二次复合为 $(z+1,w)$，在环面上即恒等，但一次映射没有不动点（$z+1/2=z$ 需要 $1/2$ 属于第一因子格，不成立）。故 $X=T/\langle\sigma\rangle$ 为光滑紧复流形，投影 $p:T\to X$ 为双层不分歧全纯覆盖。平坦度量在 $\sigma$ 下不变，下降为平坦 Kähler 度量，尤其 Ricci 平坦，所以 $c_1(X)$ 于实上同调为零。

然而 $T$ 的标准全纯顶次形式 $\Omega_T=dz\wedge dw$ 满足 $\sigma^*\Omega_T=-\Omega_T$。由第 126.2 节，$T$ 的全纯顶次形式均为它的常数倍。若 $X$ 有非零全纯顶次形式，拉回至覆盖空间 $T$ 必非零且 $\sigma$-不变；唯一常数倍不满足不变性，故不可能。于是 $H^0(X,K_X)=0$，尤其 $K_X$ 不全纯平凡。另一方面 $\Omega_T^{\otimes2}$ 在 $\sigma$ 下不变且处处非零，因覆盖局部为双全纯，这一不变截面下降给 $K_X^{\otimes2}$ 的全纯非零框架。因此 $K_X$ 在全纯 Picard 群中的阶恰为 $2$。这不需要断言它的整数第一陈类一定非零；准确的结论是该类的二倍为零，实类为零，而全纯线丛本身不平凡。

此例也直接展示 holonomy 的区别：在覆盖 $T$ 平坦平行框架沿闭路传输不变；但 $X$ 中连接到非平凡 deck 变换的闭路，在典范纤维上产生因子 $-1$。其限制 holonomy 平凡，整体的典范 holonomy 非平凡，正符合 (141.3)。这说明 Ricci 平坦是局部曲率性质，而全纯体积形式的全局存在还受整周传输的约束。

## 习题

<div data-mb-exercise="ch141-ex01">

**练习 141.1。** 假设 $c_1(X)=0$ 于实上同调、$\rho_\omega=\mathcal D F$，证明 (141.1) 中的 $C$ 不可任意选择，并直接验证解所给 Ricci 形式为零。

</div>

<div data-mb-exercise="ch141-ex02">

**练习 141.2。** 若 $K_X$ 全纯平凡且选择体积形式 $\Omega$，说明在 (141.2) 中将 $\Omega$ 改成 $a\Omega$（$a\ne0$ 常数）为何不改变同类 Ricci 平坦度量。

</div>

<div data-mb-exercise="ch141-ex03">

**练习 141.3。** 设 $X$ 紧连通 Kähler 且实第一陈类为零，$\pi_1(X)=0$。利用本章结论推出 $K_X$ 全纯平凡，并指出证明用到了哪条存在性定理。

</div>

<div data-mb-exercise="ch141-ex04">

**练习 141.4。** 对第 141.4 节的双层商，证明 $H^0(X,\Omega_X^1)$ 的复维恰为一。并指出为什么 $K_X^{\otimes2}$ 的非零全纯截面不意味着 $K_X$ 有非零全纯截面。

</div>

<div data-mb-exercise="ch141-ex05">

**练习 141.5。** 设有限群在复环面上自由地作仿射全纯等距作用，$A$ 为其中一个群元素，其到 Euclidean 覆盖空间的仿射提升的线性部分为酉矩阵 $U_A$。说明典范顶次形式在该元素拉回下的变换因子，及相应有限商具有全纯平凡典范丛的充要条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十一章)
