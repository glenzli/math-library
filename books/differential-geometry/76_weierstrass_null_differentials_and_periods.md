# 第七十六章　怎样用两份复分析数据构造一张极小曲面

极小曲面在等温坐标下的三个位置坐标都是调和函数，所以似乎可以分别寻找它们的全纯原函数。但随意选三个调和函数，所得映射一般不会保角，甚至不是浸入。复分析中有一条二次关系恰好同时编码两个正交切向量的等长性；再用一个亚纯函数和一个全纯一形式，就能解开这条关系，并把局部积分能否拼成整个曲面的问题集中到周期上。

## 76.1 保角极小浸入与空向量一形式

设 $M$ 是连通 Riemann 曲面，$F:M\to\mathbb R^3$ 为保角光滑浸入。用局部复坐标 $z=x+iy$，诱导度量为 $e^{2u}|dz|^2$，即 $|F_x|^2=|F_y|^2=e^{2u}$、$\langle F_x,F_y\rangle=0$。把 $F$ 的三个实坐标一起写成向量，定义
$$
 \boldsymbol\phi=(F_x-iF_y)\,dz.
$$
它与所选复图无关，因为每个分量是复微分的 $(1,0)$ 部分的两倍。按 (64.1) 的平均曲率公式，极小等价于 $\Delta_g F=0$；在二维等温坐标中 $\Delta_g=e^{-2u}(\partial_x^2+\partial_y^2)$，故极小恰在 $\partial_{\bar z}(F_x-iF_y)=0$ 时成立。因此极小时 $\boldsymbol\phi$ 是全纯向量值一形式。

将 Euclidean 内积复双线性延拓（不是 Hermitian 内积），保角条件给
$$
 \phi_1^2+\phi_2^2+\phi_3^2=0,\qquad
 \boldsymbol\phi\ne0\quad\text{处处}.
 \tag{76.1}
$$
第一个条件是二次微分等式：局部除去 $(dz)^2$ 后，其实部为 $|F_x|^2-|F_y|^2$、虚部为 $-2\langle F_x,F_y\rangle$。第二个条件排除两条切向量同时为零。这样的向量值一形式称为空向量一形式。

反过来，设全纯 $\boldsymbol\phi$ 满足 (76.1)，并且对每条分段光滑闭曲线 $\gamma\subset M$，
$$
 \operatorname{Re}\!\int_\gamma\boldsymbol\phi=0.
 \tag{76.2}
$$
则在固定基点后定义
$$
 F(x)=F(x_0)+\operatorname{Re}\int_{x_0}^x\boldsymbol\phi .
$$
条件 (76.2) 确保任意两条同端点路径的积分实部相同；局部全纯原函数保证它光滑且 $dF=\operatorname{Re}\boldsymbol\phi$。若在局部写 $\boldsymbol\phi=\boldsymbol v\,dz$，则 $F_x=\operatorname{Re}\boldsymbol v$、$F_y=-\operatorname{Im}\boldsymbol v$。由 (76.1) 得二者等长、正交且非零，所以给保角浸入；它的坐标局部为全纯函数的实部，故调和，得到极小性。诱导度量为
$$
 ds^2=\tfrac12\sum_j|v_j|^2 |dz|^2 .
 \tag{76.3}
$$
条件 (76.2) 也是必要的：若全局 $F$ 已存在，则积分实部就是 $\int_\gamma dF=0$。所以局部极小性、局部非退化与全局周期是三个可分别检查的条件。

## 76.2 解开空向量的二次关系

设 $\boldsymbol\phi$ 如上，在连通曲面上 $\eta=\phi_1-i\phi_2$ 不恒为零。若它恒为零，由空向量关系得 $\phi_3\equiv0$，映射的第三坐标常值，是平面情形；这时还可换环境正交轴再使用以下表示。令 $g=\phi_3/\eta$，一开始在 $\eta\ne0$ 处定义。两者全纯，商延拓为亚纯函数。因为
$$
 (\phi_1-i\phi_2)(\phi_1+i\phi_2)=-\phi_3^2,
$$
可解得
$$
 \boxed{
 \boldsymbol\phi=
   \left(\tfrac12(1-g^2),\tfrac i2(1+g^2),g\right)\eta .}
 \tag{76.4}
$$
在 $g$ 有限处，若 $\eta$ 为零则三个分量同时为零，故不允许有这样的零点。若 $g$ 有 $k$ 阶极点，为使 $g^2\eta$ 全纯，$\eta$ 至少有 $2k$ 阶零；若阶数大于 $2k$，三个分量又会同时为零。所以 $\eta$ 的零点恰好对应 $g$ 的极点，且零阶为极点阶的两倍。反过来，给一份亚纯函数 $g$ 和一份非恒零全纯一形式 $\eta$，只要满足这条零极点条件，(76.4) 就产生全纯而处处非零的空向量一形式：在有限值处由 $\eta\ne0$ 保证，在极点处由 $g^2\eta$ 非零保证。再加 (76.2) 就得到整体浸入。这是本章采用的 Weierstrass 表示规范。

若 $\eta=h(z)\,dz$，由 (76.3) 与
$|1-g^2|^2+|1+g^2|^2=2(1+|g|^4)$，
$$
 e^{2u}=\frac{|h|^2(1+|g|^2)^2}{4}.
 \tag{76.5}
$$
在极点处应从 (76.3) 的全纯分量取延拓值，而不是分别给无穷大和零相乘赋值。

## 76.3 亚纯函数其实读出了法向

用复坐标的定向选 $n=(F_x\times F_y)/|F_x\times F_y|$。在 $g$ 有限处计算得
$$
 n=\frac{(2\operatorname{Re}g,\ 2\operatorname{Im}g,\ |g|^2-1)}
                    {1+|g|^2}.
 \tag{76.6}
$$
验证方法是在 (76.4) 中将这个实向量与三个复系数作双线性内积：前两项合成 $g-\bar g g^2$，恰消去第三项 $g(|g|^2-1)$；又其范数为一，故它法于 $(F_x,F_y)$。符号可在 $g=0,h=1$ 核对（此时 $F_x$ 向第一轴、$F_y$ 向负第二轴），并用参数空间 $g\in\mathbb C,h\in\mathbb C\setminus\{0\}$ 的连通性保持。于极点取连续极限 $n=(0,0,1)$。因此 $g$ 是 Gauss 法向映射在这份指定球极投影坐标中的读数。

在 $g$ 有限且 $h\ne0$ 的区域，$\log|h|$ 调和；由全纯性直接求导得
$$
 \Delta_{\mathbb R^2}\log(1+|g|^2)
      =\frac{4|g'|^2}{(1+|g|^2)^2}.
$$
应用保角曲率公式与 (76.5)，得到
$$
 K=-\frac{16|g'|^2}{|h|^2(1+|g|^2)^4},\qquad
 -K\,dA=\frac{4|g'|^2}{(1+|g|^2)^2}\,dx\,dy .
 \tag{76.7}
$$
最后一个式子正是 Gauss 法向映射拉回单位球面积密度的表达（这里取非负面积，不要求法向映射保向）。极点处由正则浸入和连续的法向面积密度延拓。这让总曲率与亚纯函数覆盖球面的位置联系起来。下一章会用同一份数据的复相位变化，得到局部等距却有不同全局周期的曲面。

## 习题

<div data-mb-exercise="ch76-ex01">

**练习 76.1。** 在 $\mathbb C$ 上取 $g=z^k$、$\eta=2\,dz$，其中 $k\ge1$ 为整数。验证产生全局无分歧的极小浸入，并计算诱导度量与 Gauss 曲率。

</div>

<div data-mb-exercise="ch76-ex02">

**练习 76.2。** 在包含原点的复坐标盘上令 $g=z^{-k}$、$\eta=z^{2k}dz$，$k\ge1$。计算原点处 $\boldsymbol\phi$、诱导度量及法向的极限。若把 $\eta$ 的零阶改为更小或更大的整数，会出现什么问题？

</div>

<div data-mb-exercise="ch76-ex03">

**练习 76.3。** 在穿孔平面 $\mathbb C\setminus\{0\}$ 上固定 $g=z$，分别给 $\eta=dz/z$ 与 $\eta=dz/z^2$。用围绕原点一圈的留数周期判断哪一种能下降为全局极小浸入。

</div>

<div data-mb-exercise="ch76-ex04">

**练习 76.4。** 对已满足周期条件的 $\boldsymbol\phi$，考察 $\boldsymbol\phi_\alpha=e^{i\alpha}\boldsymbol\phi$，$\alpha$ 为实常数。证明其局部诱导度量不变。若 $\boldsymbol\phi$ 有某条非零的纯虚向量周期，哪些 $\alpha$ 还能满足全局的实部周期条件？

</div>

<div data-mb-exercise="ch76-ex05">

**练习 76.5。** 对练习 76.1 的全平面浸入，计算总 Gauss 曲率 $\int_{\mathbb C}K\,dA$。再证明定义域在诱导度量下完备（无需断言浸入单射）。

</div>

[查看本章题解](SOLUTIONS.md#第七十六章)
