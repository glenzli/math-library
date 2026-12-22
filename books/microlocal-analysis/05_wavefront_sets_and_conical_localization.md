# 第五章　波前集与锥内局部化

第一章已经能用一扇光滑窗和一束频率方向排除某个波前点。现在要解决的是换窗的问题：若一扇较大的窗证实某个方向没有奇性，改用一扇更小的窗，结论还成立吗？小窗在空间里只取原窗的一部分，在频率里却会把值卷到别的方向。需要估计的是，这种混合能否从锥外拖进一项衰减很慢的误差。

## 5.1 频率卷积为何能保住较小锥内的快降

继续使用[第一章](01_microlocal_analysis_foundations.md)定义 1.7 的开锥与快降。记单位球面为 $S^{n-1}=\{\xi:|\xi|=1\}$。对两个开锥 $\Gamma',\Gamma$，本章说 $\Gamma'$ 的方向闭包留在 $\Gamma$ 内，是指
$$
\overline{\Gamma'\cap S^{n-1}}\subseteq\Gamma\cap S^{n-1},
$$
其中闭包在单位球面中取。这要求保留一段角度间隔，而不是只要求 $\Gamma'\subseteq\Gamma$。

**引理 5.1（较小锥内的卷积快降）。** 设 $F$ 是 $\mathbb R^n$ 上的可测函数，满足 $|F(\eta)|\le C(1+|\eta|)^m$，其中 $C$ 有限、$m\ge0$；另设 $F$ 在 $\Gamma$ 内快降。若 $g$ 在全空间快降，且 $\Gamma'$ 的方向闭包留在 $\Gamma$ 内，则
$$
(g*F)(\xi)=\int_{\mathbb R^n}g(\sigma)F(\xi-\sigma)\,d\sigma
$$
对每个 $\xi$ 绝对可积，并在 $\Gamma'$ 内快降。这里也要求 $g$ 可测。

**证明。** 对固定 $\xi$，$1+|\xi-\sigma|\le(1+|\xi|)(1+|\sigma|)$，故足够高次的快降界保证积分绝对收敛；该估计也给出 $|\xi|\le1$ 时的统一上界。

下面取 $\xi\in\Gamma'$、$|\xi|\ge1$。由于球面上 $\overline{\Gamma'\cap S^{n-1}}$ 是紧集且留在 $\Gamma$ 内，可取 $0<\delta<1/2$，使 $|\sigma|\le\delta|\xi|$ 时 $\xi-\sigma$ 的单位方向仍在 $\Gamma$ 内。事实上，它与 $\xi/|\xi|$ 的距离至多为 $2|\sigma|/|\xi|$：先比较 $(\xi-\sigma)/|\xi-\sigma|$ 与 $(\xi-\sigma)/|\xi|$，再比较后者与 $\xi/|\xi|$，两步的距离各至多 $|\sigma|/|\xi|$。若 $\Gamma$ 已含整个球面，可直接任选这样的 $\delta$。这时也有 $|\xi-\sigma|\ge|\xi|/2$，故在 $|\sigma|\le\delta|\xi|$ 部分，可对 $F$ 用锥内快降。给定任意整数 $N\ge0$，这部分积分的模至多为
$$
2^N C_N(1+|\xi|)^{-N}\|g\|_{L^1}.
$$

在剩下的区域 $|\sigma|>\delta|\xi|$，只用 $F$ 的全局多项式界，此时
$$
1+|\xi-\sigma|\le(1+\delta^{-1})(1+|\sigma|).
$$
取 $g$ 的衰减阶大于等于 $m+N+n+1$。把其中 $m$ 阶用于抵消 $F$ 的增长，取 $N$ 阶用 $(1+|\sigma|)^{-N}\le\delta^{-N}(1+|\xi|)^{-N}$，还剩下可积的 $(1+|\sigma|)^{-n-1}$。故这部分积分也被某个常数乘以 $(1+|\xi|)^{-N}$ 控制。合并两部分即可。

**推论 5.2（换一扇较小的窗）。** 设 $u\in\mathcal D'(\Omega)$，$\chi\in C_c^\infty(\Omega)$，并且 $\widehat{\chi u}$ 在 $\Gamma$ 内快降。若 $a\in C_c^\infty(\Omega)$ 的支撑留在 $\chi$ 不为零的开集内，则 $\widehat{au}$ 在每个方向闭包留在 $\Gamma$ 内的开锥 $\Gamma'$ 内快降。

**证明。** 在 $\chi\ne0$ 处定义 $b=a/\chi$，其余处定义为零。由于 $\operatorname{supp}a$ 是一个包含在该开集内的紧集，$b$ 在开集边界附近恒零，故零延拓全空间后 $b$ 也是紧支撑光滑函数。现在 $au=b(\chi u)$。由[第四章](04_fourier_transform_of_compact_distributions.md)定理 4.3，$\widehat{\chi u}$ 全局至多多项式增长；由第一章命题 1.2，$\widehat b$ 全局快降。利用推论 4.7 的卷积公式及引理 5.1 即得结论。

这说明，若某方向已由一扇窗排除，可以在它有效的位置邻域内换成任意更小的窗，并缩窄频率锥。因此证明一个方向属于波前集时，不必遍历所有窗：若已经证明任意足够小的窗在这个方向都失败，一扇较大的成功窗也不可能存在，因为它会通过推论 5.2 传给较小的窗。

## 5.2 波前集的投影与局部运算

仍用定义 1.8 的 $\operatorname{WF}(u)$。它在 $\Omega\times(\mathbb R^n\setminus\{0\})$ 内是闭集，并关于 $\xi$ 的正倍数不变：若 $\chi,\Gamma$ 已排除 $(p,\xi^0)$，则同一个 $\chi$ 在 $p$ 的一个开邻域 $V$ 内恒为 $1$，所以同一个组合排除 $V\times\Gamma$ 内的所有点。这证明补集开，也说明正倍数不改变判定。

**定义 5.3（奇异支撑）。** $\operatorname{sing\,supp}u$ 是 $\Omega$ 中那些在任何邻域内都不能把 $u$ 表示为光滑函数的点。若两个光滑函数在开集上表示同一个分布，它们在该开集上逐点相等：若差在一点非零，由连续性可在一个小球内用非负测试函数得到非零配对。

**定理 5.4（忘掉方向，就得到奇异支撑）。** 对任意 $u\in\mathcal D'(\Omega)$，
$$
\operatorname{sing\,supp}u
=\{p\in\Omega:\text{某个 }\xi\ne0\text{ 满足 }(p,\xi)\in\operatorname{WF}(u)\}.
$$

**证明。** 若 $u$ 在 $p$ 的邻域内由光滑函数表示，选支撑留在该邻域的一扇截断，则截断后的分布由紧支撑光滑函数表示，Fourier 变换在全空间快降，因此 $p$ 不对应任何波前方向。

反过来，若 $p$ 的所有单位方向均不在波前集，则对每个方向都有一扇截断 $\chi$ 和一个开锥 $\Gamma$ 见证快降。给每个方向先选一个还包含它的较小锥，方向闭包留在原锥内。由单位球面的紧致性，有限个这样的小锥 $\Gamma'_1,\ldots,\Gamma'_N$ 已覆盖所有单位方向。取一扇在 $p$ 附近恒为 $1$ 的共同窗 $a$，其支撑含在对应的有限扇窗 $\chi_1,\ldots,\chi_N$ 都等于 $1$ 的位置邻域内。根据推论 5.2，同一个 $\widehat{au}$ 在每个 $\Gamma'_j$ 内快降。每个衰减阶只需取这有限多个常数的最大值，再在 $\xi=0$ 处用 $\widehat{au}(0)$ 的有限值补上，即得全空间快降。由定理 4.6，$au$ 由光滑函数表示；它在 $a=1$ 的邻域就是 $u$，故 $p$ 不是奇异支撑点。

**命题 5.5（光滑乘子与微分不会添出方向）。** 对 $u,v\in\mathcal D'(\Omega)$ 和 $b\in C^\infty(\Omega)$，有
$$
\operatorname{WF}(u+v)\subseteq\operatorname{WF}(u)\cup\operatorname{WF}(v),
\qquad
\operatorname{WF}(bu)\subseteq\operatorname{WF}(u).
$$
若 $b(p)\ne0$，则乘法的包含在 $p$ 处是等号，即两者在 $p$ 的全部波前方向相同。若 $P=\sum_{|\alpha|\le m}b_\alpha(x)D_x^\alpha$ 是有限阶微分算子，所有 $b_\alpha$ 光滑，则 $\operatorname{WF}(Pu)\subseteq\operatorname{WF}(u)$。

**证明。** 若 $(p,\xi^0)$ 同时被 $u$ 与 $v$ 排除，取见证位置邻域和锥的交，再在其中选一扇共同小窗及一个仍含 $\xi^0$ 的较小锥。推论 5.2 使两个变换对这组选择同时快降，故和也快降。对乘法，若 $\chi,\Gamma$ 排除 $u$ 的某个点与方向，只需令乘在 $u$ 上的函数为 $ab$，其中截断 $a$ 支撑在 $\chi=1$ 的邻域；推论 5.2 给出 $\widehat{abu}$ 在较小锥中快降。注意若两个分布在 $p$ 的某个邻域相等，其 $p$ 处的波前方向也相同：可用支撑留在该邻域内的较小窗检验双方。若 $b(p)\ne0$，便可在该点邻域对 $bu$ 乘以光滑函数 $1/b$，再用这个局部性和刚证的乘法包含，得到反向包含。

对 $D^\alpha u$，先用见证窗 $\chi$ 截断。$D^\alpha(\chi u)$ 和 $D^\alpha u$ 在 $\chi=1$ 的开集上相等，这是由分布求导的局部测试定义直接得到的。第四章定理 4.3 给出
$$
\widehat{D^\alpha(\chi u)}(\xi)=(i\xi)^\alpha\widehat{\chi u}(\xi).
$$
乘一个固定的多项式仍保留锥内快降。再在 $\chi=1$ 的邻域中选更小的截断，应用推论 5.2，便排除了 $D^\alpha u$ 的相应方向。对各项再乘 $b_\alpha$ 并取有限和，得到算子 $P$ 的结论。

## 5.3 贴在一个面上的点质量只带法向

**例 5.6（光滑面密度的全部波前方向）。** 设 $n\ge2$，写 $x=(x',x_n)$，取 $v\in C^\infty(\mathbb R^{n-1})$，令
$$
\langle T,\phi\rangle=\int_{\mathbb R^{n-1}}v(x')\phi(x',0)\,dx' .
$$
则
$$
\operatorname{WF}(T)=
\left\{\big((p',0),(0,\tau)\big):p'\in\operatorname{supp}v,\quad
\tau\in\mathbb R\setminus\{0\}\right\}.
$$

这个配对在每个固定紧集上由 $\|\phi\|_\infty$ 控制，故给出分布。若 $p$ 不在所写的基点集合内，$T$ 在其邻域为零。对其余基点，任取截断 $\chi$，局部变换为
$$
\widehat{\chi T}(\xi',\tau)=\widehat a(\xi'),\qquad a(x')=v(x')\chi(x',0).
$$
函数 $a$ 光滑紧支撑。若 $\xi'^0\ne0$，在 $(\xi'^0,\tau^0)$ 附近可取一个满足 $|\xi'|>c|(\xi',\tau)|$ 的开锥，其中 $c>0$。$\widehat a$ 关于切向频率快降，故在该锥内关于全频率也快降。

最后取 $p'\in\operatorname{supp}v$ 与 $\tau^0\ne0$。因为 $\chi$ 在 $(p',0)$ 附近恒为 $1$，而 $v$ 在 $p'$ 的任何邻域都不恒为零，$a$ 不恒为零。由定理 4.6，$\widehat a$ 也不恒为零，故存在某个固定的 $\eta'$ 使 $\widehat a(\eta')\ne0$。令 $\tau$ 与 $\tau^0$ 同号并且 $|\tau|\to\infty$，$(\eta',\tau)$ 的单位方向趋向 $(0,\tau^0)$ 的单位方向，所以终将落在任意一个含该方向的开锥内；变换却始终等于 $\widehat a(\eta')$。这排除了快降，并且对每扇起点截断都成立。这里不需要 $\widehat a(0)\ne0$：面密度可以符号相消，固定一个非零的切向 Fourier 值依然足以检测法向。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（在奇点取零，能削弱还是抹掉奇性）。** 设 $H$ 是第一章的 Heaviside 函数。证明 $xH(x)$ 在原点仍有正、负两个波前方向。对比取 $a(0)=0$、$a(x)=e^{-1/x^2}$（$x\ne0$），证明 $a$ 光滑，且 $aH$ 的波前集为空。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（沿一条射线消失，附近方向未必消失）。** 设 $P(D)$ 是非零常系数微分算子，令 $T=P(D)\delta_p$。证明它的波前集是 $\{(p,\xi):\xi\ne0\}$。再对 $n\ge2$ 的 $D_1\delta_p$，给出变换恰为零的一条非零射线，并解释为何这不足以排除相应波前方向。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（复共轭翻转频率）。** 对 $\langle\overline u,\phi\rangle=\overline{\langle u,\overline\phi\rangle}$ 定义分布的共轭。证明
$$
\operatorname{WF}(\overline u)=
\{(p,-\xi):(p,\xi)\in\operatorname{WF}(u)\}.
$$
因此若 $u=\overline u$，它的波前方向在每个基点处正负成对出现。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（反向包含何时能直接证明）。** 设 $I\subset\mathbb R$ 是开区间，$p\in I$，且 $u\in\mathcal D'(I)$ 在 $I\setminus\{p\}$ 上光滑。证明 $\operatorname{WF}(Du)=\operatorname{WF}(u)$。可对局部化后的导数使用 $D(au)=aDu+a'u$，其中 $a$ 在 $p$ 附近恒等于 $1$。再在 $\mathbb R^2$ 上举例说明，对某一个坐标求导时反向包含并不普遍成立。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（两条直线交叉时的方向）。** 令 $T=\delta(x_1)+\delta(x_2)$ 于 $\mathbb R^2$，这里每一项表示相应坐标轴上的一维积分。求 $\operatorname{WF}(T)$，特别说明在原点是否出现不沿任何坐标轴的频率方向，以及两个已有的法向是否会彼此抵消。

</div>
