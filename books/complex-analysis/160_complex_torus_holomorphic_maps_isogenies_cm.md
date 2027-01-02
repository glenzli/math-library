# 第一百六十章 复环面之间的全纯映射、同源与复乘结构

前几章构造了复环面的射影嵌入及其代数方程。本章从局部全纯提升出发，证明两个复环面之间的全纯映射均由复线性映射复合平移得到。对于非恒定映射，相应格的包含关系决定其映射次数，并由此建立同源与复乘的基本解析理论。

## 160.1 局部微分的周期性

设两个格为 $\Lambda,\Lambda'\subset\mathbb C$，对应复环面 $E=\mathbb C/\Lambda$、$E'=\mathbb C/\Lambda'$，商映射记 $\pi,\pi'$。设 $f:E\to E'$ 全纯，考虑 $F=f\circ\pi:\mathbb C\to E'$。

在任意 $z\in\mathbb C$ 的充分小邻域内，利用 $\pi'$ 的局部逆映射，将 $F$ 表示为全纯复值函数 $\widetilde F$ 的格类。任意两个局部提升在连通交集上的差连续且取值于离散格 $\Lambda'$，故为常数；其导数相同，因而可拼合为全平面上的全纯函数 $h(z)$。由 $F(z+\lambda)=F(z)$（$\lambda\in\Lambda$），比较平移对应邻域内的局部提升，知两者也仅相差格向量，从而

$$
h(z+\lambda)=h(z).
$$

函数 $h$ 为双周期整函数，由基本域紧致性可知在全平面有界，故由 Liouville 定理有 $h(z)\equiv c$。取 $d\in\mathbb C$ 使 $[d]_{\Lambda'}=F(0)$。映射 $F(z)-[cz+d]_{\Lambda'}$ 的局部全纯提升导数为零，故局部常值；定义域连通且该映射在零点为零格类，故处处为零。于是

$$
\boxed{f([z]_\Lambda)=[cz+d]_{\Lambda'}.}
$$

上述论证仅使用局部提升及其导数的相容性，并不需要预先构造全局复值提升。

## 160.2 何时线性映射定义良好

上式与原周期独立性要求：对所有 $\lambda\in\Lambda$，$c\lambda\in\Lambda'$。反过来只要满足

$$
c\Lambda\subset\Lambda',
$$

上述条件也充分：相应公式确实与格代表无关，并定义全纯映射。当 $c=0$ 时映射为常值；当 $c\ne0$ 时，其在商的局部坐标中导数恒为 $c$，故处处非零，且为满射，因为对目标点任一代表 $w\in\mathbb C$，取 $z=(w-d)/c$ 即得一个原像。

减去目标平移 $[d]$ 后，可以把非恒定全纯映射化为保原点的群同态

$$
\varphi_c([z]_\Lambda)=[cz]_{\Lambda'}.
$$

该满射群同态具有有限核，称为同源（isogeny）。此处采用复环面上的解析定义，后续可在椭圆函数坐标中研究其表达。

核为 $\{[z]_\Lambda:cz\in\Lambda'\}$。乘 $c$ 给群同构

$$
\ker\varphi_c=c^{-1}\Lambda'/\Lambda
\ \cong\ \Lambda'/c\Lambda .
$$

由于 $c\ne0$，$c\Lambda$ 是满秩子格。选 $\Lambda,\Lambda'$ 的有向基，$c$ 在这两个基下对应一个整数矩阵 $M$（它将源格基映到目标格的整数线性组合）。矩阵实行列式非零，子格指数 $[\Lambda':c\Lambda]=|\det M|$。可以通过基本平行四边形面积验证：一个子格基本胞含每个商群代表的一份目标格基本胞，边界零面积，故指数等于面积比。复乘法把实平面面积缩放为 $|c|^2$，所以

$$
\boxed{\deg\varphi_c=|\ker\varphi_c|
=[\Lambda':c\Lambda]
=\frac{|c|^2\operatorname{area}(\mathbb C/\Lambda)}
{\operatorname{area}(\mathbb C/\Lambda')}.}
$$

由于每个纤维是核的一个陪集，而映射导数非零，所有局部次数均为一，故上述核点数也等于映射次数。复合目标平移不改变次数。

## 160.3 整数乘法与挠点

当源、目标为相同环面 $E$ 时，任意整数 $m\ne0$ 定义乘法图

$$
[m]:E\to E,\qquad[z]\mapsto[mz].
$$

由面积比得次数 $m^2$，核称为 $m$ 挠点群 $E[m]$（$m>0$ 时常用此记号）。若 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，这些点有明确代表

$$
\left[\frac{r\omega_1+s\omega_2}{m}\right],
\qquad 0\le r,s<m.
$$

它们互异，且每个 $[z]$ 满足 $mz\in\Lambda$ 时都在其中，因此 $E[m]\cong(\mathbb Z/m\mathbb Z)^2$。对于一个一般目标点 $[w]$，乘法图的 $m^2$ 个原像就是 $[w/m]$ 加这 $m^2$ 个挠点。若相继作两个非零整数乘法，则 $[m]\circ[n]=[mn]$，次数相乘为 $m^2n^2$，与直接计数一致。

## 160.4 Weierstrass 坐标下的乘法图

以 $E$ 的原点为零，令 $x(z)=\wp(z)$、$y(z)=\wp'(z)$。第157章将 $E$ 识别为 $y^2=4x^3-g_2x-g_3$ 加唯一无穷远点的非奇异三次曲线；原点对应无穷远点。对 $m\ne0$，$x(mz)$、$y(mz)$ 都是关于源格的椭圆函数，故第59章的函数域结论将其表达为 $x(z),y(z)$ 的有理函数。

进一步，函数 $x(mz)$ 为偶函数，故可仅以 $x(z)$ 的有理函数表示。由椭圆函数域由 $x,y$ 生成，且满足 $y^2=4x^3-g_2x-g_3$，通过分母有理化可将任意有理表达唯一化为 $A(x)+yB(x)$，其中 $A,B$ 为有理函数。唯一性由 $y$ 的奇性、$x$ 的偶性及 $\wp$ 的非恒定性给出（若 $A(x)+yB(x)=0$，分别对 $z$ 及 $-z$ 代入，相加相减即得两项恒零）。对于偶函数，必有 $B=0$。因此存在有理函数 $R_m$ 满足

$$
x(mz)=R_m(x(z)).
$$

由 $m$ 的整数乘法，左端在每个 $m$ 挠点处有恰二阶极点，所以极点总阶为 $2m^2$。函数 $x:E\to\mathbb P^1$ 的映射次数为二（第58章的零极点计数公式），而非恒定有理函数 $R_m$ 的次数为其球面映射次数。避开有限个相关分歧值的普通纤维进行计数可知复合次数为两者次数之积，故 $\deg R_m=m^2$。对恒等式微分又得

$$
y(mz)=\frac1m R_m'(x(z))\,y(z).
$$

例如 $m=2$，第59章的加法公式取两参数合并的极限给

$$
R_2(x)=-2x+\frac{(6x^2-g_2/2)^2}{4(4x^3-g_2x-g_3)}.
$$

这里 $\wp''=6\wp^2-g_2/2$ 可由 Weierstrass 微分方程在 $\wp'\ne0$ 处微分并作亚纯延拓得到。该有理函数次数为四，与前述次数公式一致；分母为零处的取值须按亚纯延拓及射影坐标理解。

## 160.5 复乘：何时有非整数的自同源

将格缩放为 $\Lambda=\mathbb Z+\tau\mathbb Z$，$\operatorname{Im}\tau>0$。保原点的自全纯映射对应

$$
\operatorname{End}(E)=\{c\in\mathbb C:c\Lambda\subset\Lambda\}.
$$

若 $c$ 属于这个集合，则存在整数 $a,b,e,f$ 使 $c=a+b\tau$、$c\tau=e+f\tau$。因此

$$
b\tau^2+(a-f)\tau-e=0.
$$

若 $b=0$，由 $\operatorname{Im}\tau>0$ 得 $a=f,e=0$，从而 $c=a\in\mathbb Z$。若 $b\ne0$，则 $\tau$ 满足整数二次方程。由于 $\tau$ 非实，其有理数域上的最小次数恰二，且二次域为虚二次域。

反之，若 $\tau$ 为虚二次数，则可取整系数方程 $A\tau^2+B\tau+C=0$，其中 $A\ne0$。令 $c=A\tau$，该数非整数，且 $c\cdot1=A\tau$、$c\tau=-C-B\tau$ 均属于格。因此存在非整数自同源恰当且仅当 $\tau$ 为虚二次数。此为解析复环面的复乘判据；相应自同源环未必是该虚二次域的最大整数环。

例如方格 $\tau=i$，由 $c=a+bi$ 的格条件直接得 $\operatorname{End}(E)=\mathbb Z[i]$，非零自同源次数为 $a^2+b^2$。六角格取 $\tau=e^{2\pi i/3}$，满足 $\tau^2+\tau+1=0$，则 $\operatorname{End}(E)=\mathbb Z[\tau]$，对应次数 $|a+b\tau|^2=a^2-ab+b^2$。这里次数始终是非负整数，因为它亦是格指数。下一章将用 sigma 进一步把整数挠点及乘法有理函数的分母组织成显式除法函数。

## 习题

<div data-mb-exercise="ch160-ex01">

证明任意两个复环面之间的全纯映射均为复乘加平移，并写出对应的格包含条件。

</div>

<div data-mb-exercise="ch160-ex02">

证明非恒定映射为无分歧满射，计算同源的核、格指数和面积次数公式。

</div>

<div data-mb-exercise="ch160-ex03">

确定整数乘法图的次数、挠点群及任意目标点的原像，并核对乘法次数的组合律。

</div>

<div data-mb-exercise="ch160-ex04">

证明 $x(mz)=R_m(x(z))$，求有理函数次数及 $y(mz)$ 的微分表达；核对倍点 $R_2$ 公式。

</div>

<div data-mb-exercise="ch160-ex05">

证明非整数自同源等价于 $\tau$ 虚二次，并计算方格、六角格自同源次数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十章)
