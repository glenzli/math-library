# 第三百二十六章　约化 Orlik–Solomon 代数、射影补集与仿射锥化：怎样把共同的一维对数方向精确分离？

中心超平面配置的补集中，每个超平面的对数一形式都含有沿整体复数缩放方向的一部分。选一个超平面作基准，把其他生成元与它相减，就得到不感受公共缩放的对数形式。相应的组合代数操作恰是 Orlik–Solomon 代数上的边界算子之核。本章先给出纯代数的分解，再由中心补集的乘积同构得到射影补集的上同调。最后通过对一般仿射配置锥化，给出仿射超平面补集的 Poincaré 多项式公式。

## 326.1 OS 代数上的边界及其核

设 $M$ 为非空有限无环拟阵，任取元素 $e_0$，令 $A=A(M)$ 为整数系数的 Orlik–Solomon 代数，沿用[第 323 章](323_orlik_solomon_algebra_and_nbc_flag_basis.md)的外代数生成元与边界算子 $\partial$。边界算子定义在外代数上，但实际上也下降为 $A$ 上的次数负一算子：对于回路理想的任一生成元 $\partial e_C$，再次作用边界便为零；根据带符号 Leibniz 法则，整个理想被 $\partial$ 保持。故 $\partial^2=0$ 在商代数中仍成立。

定义约化 OS 代数
$$
 \overline A=\ker(\partial:A\to A).
 \tag{326.1}
$$
它是分次子代数，因为若两个齐次元的边界皆为零，则其乘积的边界也是零。选取元素 $e_0$ 对应生成元 $x=e_{e_0}$，则 $\partial x=1$、$x^2=0$。

**定理。** 有整数分次群分解
$$
 A=\overline A\oplus x\overline A,
 \tag{326.2}
$$
其中乘 $x$ 把 $\overline A$ 的次数增加一。更精确地，该分解给出分次反交换代数同构
$$
 A\cong\overline A\otimes_{\mathbb Z}\bigwedge_{\mathbb Z}(x),
 \tag{326.3}
$$
右侧为分次张量积，$x$ 是外代数的一次生成元。

**证明。** 对任一齐次元 $a\in A$，有
$$
 \partial(x\partial a)=\partial a-x\partial^2a=\partial a.
$$
因此 $a-x\partial a$ 属于 $\overline A$；又因 $\partial^2a=0$，$\partial a\in\overline A$。由
$$
 a=(a-x\partial a)+x\partial a
$$
即知两个子群相加得到 $A$。若 $b+xc=0$ 且 $b,c\in\overline A$，施加 $\partial$ 得 $c=0$，再得 $b=0$。因此直和分解成立，并且乘 $x$ 在 $\overline A$ 上单射。

从张量积到 $A$ 的映射令其两个因子分别按给定包含映入 $A$，用乘法合成。由于两个因子满足分次反交换关系，且 $x^2=0$，这给出分次代数同态。式 (326.2) 的直接分解恰说明它为整数群上的双射，所以也是分次代数同构。证毕。

约化代数作为子群由 $A$ 中自由有限秩次数部分的子群组成，故各次也是自由有限秩的。式 (326.2) 直接给出
$$
 \operatorname{Hilb}_{A}(t)=(1+t)\operatorname{Hilb}_{\overline A}(t).
 \tag{326.4}
$$

## 326.2 差生成元与约化特征多项式

**命题。** 约化代数 $\overline A$ 由所有差元素 $e_i-x$（$i\ne e_0$）作为一次生成元生成。

**证明。** 每个差元素的边界为 $1-1=0$，因此它们生成的子代数 $B$ 包含于 $\overline A$。原代数由全部 $e_i$ 生成，并且 $e_i=(e_i-x)+x$；将任意乘积展开，因分次反交换性和 $x^2=0$，各项可写成不含 $x$ 的差元素乘积，或 $x$ 乘差元素乘积（至多附一个符号）。所以 $A=B+xB$。对任意 $a\in\overline A$，写 $a=b+xc$ 且 $b,c\in B$，施加 $\partial$ 得 $\partial a=c=0$，故 $a=b\in B$。因此两个子代数相同，证毕。

由第 323 章的 Hilbert 多项式公式，设拟阵秩为 $r\ge1$，则
$$
 \operatorname{Hilb}_{\overline A}(t)
 =\frac{(-t)^r\chi_M(-1/t)}{1+t}
 =(-t)^{r-1}\overline\chi_M(-1/t),
 \tag{326.5}
$$
其中 $\overline\chi_M(z)=\chi_M(z)/(z-1)$。该商确为多项式：根据拟阵特征多项式的子集展开，因 $E$ 非空，
$$
 \chi_M(1)=\sum_{S\subseteq E}(-1)^{|S|}=0.
$$
代入 $z=-1/t$ 时，因子 $z-1=-(1+t)/t$，恰与式 (326.4) 的因子吻合。

例如 $U_{2,3}$ 中取一号为基准，令 $x=e_1$。两个差生成元分别为 $u=e_2-e_1$、$v=e_3-e_1$，它们的外积
$$
 uv=e_2e_3-e_1e_3+e_1e_2=0
$$
恰由唯一回路关系消去。约化代数由常数和两个一次差类组成，Hilbert 多项式为 $1+2t$；乘以 $1+t$ 恢复原代数的 $1+3t+2t^2$。

## 326.3 中心复配置的射影补集

设 $\mathcal A$ 为 $\mathbb C^d$ 中非空中心复超平面配置，线性方程为 $\alpha_i=0$，选定其中一个 $H_0=\ker\alpha_0$。原补集 $X$ 中 $\alpha_0$ 从不为零，故可以考虑截面
$$
 Y=\{y\in\mathbb C^d:\alpha_0(y)=1,\ \alpha_i(y)\ne0\text{ 对所有 }i\ne0\}.
$$
这个截面是去除限制超平面后的 $(d-1)$ 维复仿射空间。定义
$$
 \begin{aligned}
 X&\longrightarrow\mathbb C^*\times Y,\
 z&\longmapsto(\alpha_0(z),z/\alpha_0(z)).
 \end{aligned}
 \tag{326.6}
$$
因为所有 $\alpha_i$ 线性，第二坐标确实位于 $Y$；反向映射把 $(s,y)$ 送为 $sy$，同样满足全部非零条件，故二者互逆且为光滑乃至全纯同构。

此外 $Y$ 可同构于射影补集 $\mathbb{CP}^{d-1}\setminus\bigcup_i\mathbb P(H_i)$：每个该补集中的复直线都有唯一满足 $\alpha_0=1$ 的向量代表，正是 $Y$ 中一点；射影补集整个落入 $\alpha_0\ne0$ 的仿射坐标图中，故这一同构也是自然的仿射图识别。

在乘积坐标 $(s,y)$ 下，$\alpha_0(z)=s$，$\alpha_i(z)=s\alpha_i(y)$。所以其对数形式具有分解
$$
 \omega_0=\frac{ds}{2\pi\mathrm i s},\qquad
 \omega_i-\omega_0=\frac{d\alpha_i(y)}{2\pi\mathrm i\alpha_i(y)}.
 \tag{326.7}
$$
这里第二个形式仅来自 $Y$，而第一个形式是 $\mathbb C^*$ 的一次上同调生成元。

[第 324 章的 Orlik–Solomon 上同调定理](324_complex_arrangement_logarithmic_forms_and_cohomology.md)已经证明 $A(M)\otimes\mathbb C$ 与 $H^*(X;\mathbb C)$ 同构。结合式 (326.7)，约化代数的差生成元全部来自 $Y$ 上的类，因此 $\overline A\otimes\mathbb C$ 的像位于 $H^*(Y;\mathbb C)$ 的乘积拉回子代数内。这个拉回单射，因为嵌入切片 $\{1\}\times Y$ 后再拉回所得为恒等映射。

反过来，对任意 $Y$ 的上同调类，先将它拉到整个乘积，再由 OS 同构表示成 $a+xb$（$a,b\in\overline A\otimes\mathbb C$）。拉回到切片 $\{1\}\times Y$ 时，$x$ 所代表的 $\omega_0$ 消失，原类就是 $a$ 在切片的像。故
$$
 H^*(Y;\mathbb C)\cong\overline A\otimes\mathbb C.
 \tag{326.8}
$$
式 (326.2) 的代数分解在几何中确实对应公共复数缩放方向 $\mathbb C^*$ 与射影补集的乘积，而不只是形式上的 Hilbert 多项式分因子。

## 326.4 一般仿射配置的中心锥化

现取一般有限复仿射超平面配置 $\mathcal B$ 于 $\mathbb C^d$，每个超平面方程为 $\ell_i(y)=b_i$，其中 $\ell_i$ 非零线性且 $b_i$ 可非零。定义其中心锥化 $c\mathcal B$ 为 $\mathbb C^{d+1}$（坐标 $(x,z)$）中的中心配置：
$$
 z=0,\qquad \ell_i(x)-b_i z=0\quad(i\in E).
$$
称 $z=0$ 为加入的基准超平面。记原仿射配置补集为 $Y_{\mathcal B}$，锥化补集为 $X_{c\mathcal B}$。在后者中 $z\ne0$，故取 $y=x/z$ 得光滑同构
$$
 X_{c\mathcal B}\cong\mathbb C^*\times Y_{\mathcal B},
 \quad (x,z)\longmapsto(z,x/z).
 \tag{326.9}
$$
原仿射配置就是以 $z=1$ 截取得到的去锥化，因此可用式 (326.8) 对锥化拟阵计算其上同调环的约化代数。

与此同时，锥化还给特征多项式一个精确的因子关系。将配置特征多项式按[第 315 章的交叉偏序及子集展开](315_hyperplane_arrangements_and_finite_field_method.md)定义；该定义和子集展开式的有限偏序证明同样适用于复仿射空间（用复维数）。

**定理。**
$$
 \chi_{c\mathcal B}(t)=(t-1)\chi_{\mathcal B}(t).
 \tag{326.10}
$$

**证明。** 对原配置的任意子族 $S$，记其原仿射交集为 $Y_S$，其齐次化方程组（不含额外方程 $z=0$）的解空间为 $L_S$。令 $L_S^0=L_S\cap\{z=0\}$。由中心配置子集展开，所有齐次化子族的项可以按是否选入 $z=0$ 逐一配对：这一对的合计为
$$
 (-1)^{|S|}\big(t^{\dim L_S}-t^{\dim L_S^0}\big).
$$
考虑 $L_S$ 上的线性投影 $(x,z)\mapsto z$。若原交集 $Y_S$ 为空，则 $L_S$ 不存在 $z\ne0$ 的点（否则 $x/z\in Y_S$）。所以 $L_S=L_S^0$，该对贡献为零。若 $Y_S$ 非空，则存在 $z=1$ 的点，投影满射且核为 $L_S^0$。其 $z=1$ 的纤维同构于 $Y_S$，故
$$
 \dim L_S^0=\dim Y_S,\qquad
 \dim L_S=\dim Y_S+1.
$$
所以该对贡献恰为 $(-1)^{|S|}(t-1)t^{\dim Y_S}$。对全部 $S$ 求和，仅剩 $Y_S$ 非空者，得到 $(t-1)$ 乘以原仿射配置的子集展开式。证毕。

这个证明不要求仿射配置的系数是整数或有理数，因而比利用有限域计数验证相同恒等式的途径有更一般的适用范围。

## 326.5 仿射补集的 Betti 数公式

由式 (326.9) 及 Künneth 分解，
$$
 P_{X_{c\mathcal B}}(t)=(1+t)P_{Y_{\mathcal B}}(t).
$$
再把中心配置上同调计数公式和式 (326.10) 代入，
$$
 \begin{aligned}
 (1+t)P_{Y_{\mathcal B}}(t)
 &=(-t)^{d+1}\chi_{c\mathcal B}(-1/t)\\
 &=(-t)^{d+1}(-1/t-1)\chi_{\mathcal B}(-1/t)\\
 &=(1+t)(-t)^d\chi_{\mathcal B}(-1/t).
 \end{aligned}
$$
多项式环中消去非零因子 $1+t$，得到一般复仿射超平面配置的补集计数公式
$$
 P_{Y_{\mathcal B}}(t)=(-t)^d\chi_{\mathcal B}(-1/t).
 \tag{326.11}
$$
这里指数是所在仿射空间的复维数，而不单是法向量的秩；前者和交叉子空间的维数正好在特征多项式中相配。

例如复直线去除 $m$ 个不同点时，原配置的特征多项式为 $t-m$，锥化成复平面中 $m+1$ 条互不相同的过原点直线，其特征多项式是 $(t-1)(t-m)$。由式 (326.11)，去除这些点后的复直线的 Poincaré 多项式是 $1+mt$：它有一个零次类、每个移除点各贡献一个独立的一次绕行类，而没有更高次上同调。这一结果的组合来源就是交叉偏序中的 $m$ 个零维元素。

## 习题

<div data-mb-exercise="ch326-ex01">

对 $U_{2,3}$ 取元素一为基准，计算两个差生成元及其外积，写出约化 OS 代数的 Hilbert 多项式，并核对式 (326.5)。

</div>

<div data-mb-exercise="ch326-ex02">

令 $h:A^p\to A^{p+1}$ 为左乘基准生成元 $x$。证明 $\partial h+h\partial=\operatorname{id}$，并解释为何由此得带边界算子的 OS 代数作为链复形是正合的。

</div>

<div data-mb-exercise="ch326-ex03">

对复直线中的三个点 $0,1,2$，写出锥化配置于 $\mathbb C^2$ 中的四条超平面，求锥化特征多项式与原补集 Poincaré 多项式。

</div>

<div data-mb-exercise="ch326-ex04">

在 $\mathbb C^2$ 中考虑仿射超平面 $x=0,x=1,y=0$。用非空交集子集展开求特征多项式，计算仿射补集的 Poincaré 多项式，并求其锥化补集的 Poincaré 多项式。

</div>

<div data-mb-exercise="ch326-ex05">

给定复平面中 $m\ge2$ 条互不相同的过原点直线，求其射影补集的一次 Betti 数，分别从约化特征多项式和射影直线去掉 $m$ 个点的视角解释。

</div>
