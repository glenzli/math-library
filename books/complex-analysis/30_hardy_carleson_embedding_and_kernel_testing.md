# 第三十章　圆盘 Hardy 空间的 Carleson 嵌入与核检验

Hardy 范数由圆周上的平方平均定义。给定圆盘内的有限正测度，考虑相应的盘内平方积分能否由 Hardy 范数一致控制，例如测度集中在某条半径或趋于边界的离散点集上。这一估计能否成立取决于测度在接近边界各区域内的分布。本章建立 Carleson 盒条件及其与归一化再生核检验、Hardy 空间嵌入之间的等价关系。

## 30.1 Carleson 盒条件与归一化核检验

沿用[第二十章](20_hardy_space_and_l2_boundary_values.md)的单位圆盘 $\mathbb D$、圆周 $\mathbb T$ 和归一化弧长测度 $m$。对非空开弧 $I\subset\mathbb T$，令 $\ell=m(I)$。允许 $I=\mathbb T$；当 $I$ 是真弧时定义
$$
 S(I)=\{z\in\mathbb D\setminus\{0\}:z/|z|\in I,\quad 1-|z|\le\ell\},
 \qquad S(\mathbb T)=\mathbb D .
 \tag{30.1}
$$
设 $\mu$ 是盘内的有限非负 Borel 测度，写 $[\mu]_{\mathrm C}=\sup_I\mu(S(I))/m(I)$。这个常数有限时称 $\mu$ 为 Carleson 测度。全纯函数 $f$ 在盘内逐点有值，却未必平方可积于 $\mu$。我们要判断何时每个 $f\in H^2$ 都有 $f\in L^2(\mu)$，且赋值 $J_\mu f=[f]_{L^2(\mu)}$ 定义一个有界算子。

对 $a\in\mathbb D$，第二十章的归一化核是
$$
 k_a(z)=\frac{\sqrt{1-|a|^2}}{1-\overline a z},
 \qquad\|k_a\|_{H^2}=1 .
$$
给定一段长度为 $\ell$ 的真弧，取 $a=(1-\ell)\zeta_I$，其中 $\zeta_I$ 为弧心。对盒中 $z=r\zeta$，有 $1-|a|^2\ge\ell$，其次
$$
 |1-\overline a z|
 \le 1-(1-\ell)r+|\zeta-\zeta_I|
 \le (2+\pi)\ell .
$$
因此，在整个盒中有 $|k_a|^2\ge (2+\pi)^{-2}\ell^{-1}$。对全圆则直接取 $a=0$、$k_0=1$。若所有归一化核均满足一致估计 $\int |k_a|^2\,d\mu\le B$，则必有 $[\mu]_{\mathrm C}\le(2+\pi)^2B$。该估计说明归一化核的局部集中性质能够控制各 Carleson 盒的质量与对应弧长之比。

## 30.2 圆周最大函数与非切向最大函数

对 $g\in L^1(\mathbb T)$ 定义圆周最大函数
$$
 Mg(\zeta)=\sup_{\substack{I\text{ 以 }\zeta\text{ 为弧心}\\
                          \text{或 }I=\mathbb T}}
               \frac{1}{m(I)}\int_I |g|\,dm .
$$
它满足 $\|Mg\|_2^2\le24\|g\|_2^2$。为证明此界，对集合 $Mg>s$ 中每一点，选取一段平均值超过 $s$ 的弧。固定弧长的平均随弧心连续，故该集合为开集。任取其紧子集并选取有限子覆盖，再按弧长递减的顺序依次选取互不相交的弧；每条未被选取的弧均包含于某条已选弧的三倍弧中（若长度超过整圆，则取整圆）。于是 $m(Mg>s)\le3\|g\|_1/s$。将 $g$ 分解为由 $|g|>s/2$ 确定的部分及其余部分，后者的最大函数至多为 $s/2$，故
$$
 m(Mg>s)\le \frac6s\int_{\{|g|>s/2\}}|g|\,dm .
$$
乘 $2s$ 积分，并换序，便得到上述平方范数界。

令 $Nf(\zeta)=\sup\{|f(z)|:z\in\mathbb D,\ |z-\zeta|<5(1-|z|)\}$，即固定张角的非切向最大函数。由 Poisson 公式，$|f(z)|$ 不超过 $|f^*|$ 的 Poisson 平均。设 $\delta=1-|z|$，若 $|z-\zeta|<5\delta$，则对任意圆周点 $\eta$ 有 $|\eta-z|\ge\delta$；当 $|\eta-\zeta|\ge10\delta$ 时还有 $|\eta-z|\ge|\eta-\zeta|/2$。据此可分区估计：
- 在 $|\eta-\zeta|<10\delta$ 的部分，核至多 $2/\delta$，该弧长度为 $O(\delta)$。
- 在 $10\cdot2^j\delta\le|\eta-\zeta|<10\cdot2^{j+1}\delta$ 的环带，核至多为 $C2^{-2j}/\delta$，包住它的弧长度为 $O(2^j\delta)$。

利用相应的弧平均控制各区域的圆周积分，再对几何级数求和，得到 $Nf(\zeta)\le C M(f^*)(\zeta)$，从而
$$
 \|Nf\|_{L^2(m)}\le C\|f\|_{H^2}.
 \tag{30.2}
$$
当近端或远端区域对应的弧长估计超过整圆时，取整圆即可，相应估计仍成立。因此所得常数与 $f$ 及盘内点的位置无关。

## 30.3 Hardy 空间的 Carleson 嵌入定理

**定理 30.1（圆盘的 $H^2$ Carleson 嵌入）。** 以下三条等价，且其中的三个平方型常数在绝对乘法常数意义下等价：
$$
 [\mu]_{\mathrm C}<\infty,\qquad
 \sup_{a\in\mathbb D}\int_{\mathbb D}|k_a|^2\,d\mu<\infty,\qquad
 \int_{\mathbb D}|f|^2\,d\mu\le C_\mu\|f\|_{H^2}^2
 \quad(f\in H^2).
 \tag{30.3}
$$

**证明。** 由嵌入界可立即得到所有归一化核上的上界；由核上界推出盒条件已在 30.1 节证明。反之，令 $E_s=\{\zeta\in\mathbb T:Nf(\zeta)>s\}$。该集合为所有满足 $|f(z)|>s$ 的 $z$ 所对应开集 $\{\zeta:|z-\zeta|<5(1-|z|)\}$ 的并，故为开集。对每个满足 $|f(z)|>s$ 的非零 $z$，取以 $z/|z|$ 为弧心、归一化长度 $\delta=1-|z|$ 的弧 $I_z$。对其中每个 $\zeta$，有
$$
 |z-\zeta|\le\delta+\pi\delta<5\delta .
$$
因此 $I_z\subset E_s$。若 $E_s$ 不是整圆，$I_z$ 必包含于某个开弧连通分量 $I$ 中；该分量的长度至少为 $\delta$，故 $z\in S(I)$。若 $z=0$ 且 $|f(0)|>s$，则 $E_s$ 为整圆，取整圆对应的盒即可。不同开弧分量两两不交，因此
$$
 \mu(\{z:|f(z)|>s\})\le[\mu]_{\mathrm C}\,m(E_s).
$$
对两边乘 $2s$ 并从零积分到无穷远，按层积分再用 (30.2)，得到所需嵌入界。$\square$

定理表明，归一化再生核上的一致估计已足以推出整个 $H^2$ 空间的嵌入界。其证明以核的局部下界及 Carleson 盒覆盖两项性质为基础，并不要求该核族包含全部单位向量。Carleson 引入这类测度的历史来源参见[其 1962 年论文](https://doi.org/10.2307/1970375)。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　单原子测度。** 令 $\mu=w\delta_a$，其中 $w>0$、$a\in\mathbb D$。精确求 $[\mu]_{\mathrm C}$ 与 $\|J_\mu\|^2$，并比较其比值。情形 $a=0$ 也须考虑。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　径向分布测度。** 将 $(1-r)^\beta\,dr$（$\beta>-1$）沿 $r\mapsto r\in\mathbb D$ 推前。求弧 $I$ 含角方向 $1$ 时对应的盒质量，并确定使嵌入有界的全部 $\beta$。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　有限非 Carleson 测度。** 在 $z_j=1-2^{-j}$（$j\ge1$）处赋权 $j^{-2}$。证明 $\mu$ 为有限测度但不是 Carleson 测度，并给出具体的 $H^2$ 函数，使其关于该盘内测度的平方积分发散。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　非切向区域的张角。** 将 $Nf$ 中的非切向区域改为 $|z-\zeta|<A(1-|z|)$，其中 $A>1$。取 $0<\kappa<\min(1,(A-1)/\pi)$，用长度为 $\kappa(1-|z|)$ 的弧覆盖盘内高值点对应的边界区域。证明仍可得到 30.3 节的上水平集估计，常数至多增加一个 $\kappa^{-1}$ 因子。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　面积测度的盒质量。** 对归一化面积测度 $dA=d x\,d y/\pi$，求 $\mu(S(I))$ 关于 $\ell=m(I)$ 的精确表达式，并求小弧情形 $\mu(S(I))/m(I)$ 的首阶渐近项。

</div>
