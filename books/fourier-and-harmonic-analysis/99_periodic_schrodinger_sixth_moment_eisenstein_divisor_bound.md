# 第九十九章 周期六阶时空矩、Eisenstein 整数与约数上界

上一章把周期 Schrödinger 演化的六阶时空矩控制到整数三频率的共振表示数。与连续抛物线纤维的圆周积分不同，周期模型需要计数落在相应圆周上的格点。我们将这一计数转换为三角格上的二次型方程，并利用 Eisenstein 整数环的 Euclidean 除法和约数界推导 $N^\epsilon$ 损失的周期 Strichartz 估计。本章给出完整的初等数论证明，而不使用更深的格点分布或解析数论定理。

## 99.1 三频率共振的正定二次型

继续记
$$
r_N(s,E)=\#\{(n_1,n_2,n_3)\in[-N,N]^3\cap\mathbb Z^3:
n_1+n_2+n_3=s,\ n_1^2+n_2^2+n_3^2=E\}.
$$
若共振类非空，则 $E\le3N^2$ 且
$$
3E-s^2=(n_1-n_2)^2+(n_2-n_3)^2+(n_3-n_1)^2\ge0.
$$
令 $u=n_1-n_3,v=n_2-n_3$，得
$$
H=\frac{3E-s^2}{2}=u^2-uv+v^2\in\mathbb Z_{\ge0}.
$$
对固定 $s$，$n_3=(s-u-v)/3$，其余两项由 $u,v$ 恢复。因此任一共振三元组都映入方程
$$
u^2-uv+v^2=H
$$
的整数解，并且这个映射单射。反向恢复还附带 $s-u-v$ 被 $3$ 整除及 $[-N,N]$ 的大小约束；为求上界，可以舍弃这些约束。若 $H=0$，由 $u^2-uv+v^2=(u-v/2)^2+3v^2/4$，只能 $u=v=0$，共振类至多一项。若 $H>0$，则 $H\le 3E/2\le(9/2)N^2$。所以问题归结为控制正整数 $H$ 的二次型表示数。

## 99.2 Eisenstein 整数环的 Euclidean 除法

取 $\omega=e^{2\pi i/3}$，满足 $\omega^2+\omega+1=0$、$\bar\omega=\omega^2$，定义环
$$
\mathcal R=\mathbb Z[\omega]=\{u+v\omega:u,v\in\mathbb Z\}.
$$
范数（在本节指代数整数的平方复模）
$$
\mathcal N(u+v\omega)=(u+v\omega)(u+v\bar\omega)=u^2-uv+v^2
$$
非负整数，仅零元的范数为零，且具有乘法性。它的单位正是范数为一的元素：若可逆则范数的正整数乘积为一；若 $\mathcal N(z)=1$，则逆为 $\bar z\in\mathcal R$。由 $u^2-uv+v^2=(u-v/2)^2+3v^2/4=1$，得 $|v|\le1$；逐个 $v=-1,0,1$ 求 $u$ 可数出恰六个单位 $1,-1,\omega,-\omega,\omega^2,-\omega^2$。

对于 $a,b\in\mathcal R,b\ne0$，将复数 $a/b=x+y\omega$ 唯一写为两个实系数，取整数 $u,v$ 使 $|x-u|,|y-v|\le1/2$。令 $q=u+v\omega$，余数 $r=a-bq$，则
$$
\mathcal N(r)=\mathcal N(b)\big[(x-u)^2-(x-u)(y-v)+(y-v)^2\big]
\le\frac34\mathcal N(b)<\mathcal N(b).
$$
括号上界来自每个平方至多 $1/4$、乘积绝对值至多 $1/4$。这证明了 Euclidean 除法。

为使后续约数估计的代数基础明确，回顾从上述除法得到唯一分解的三个步骤。首先 Euclidean 算法不断取较小范数余数，必有限结束；末个非零余数是最大公因数，并由逐步回代写成两元素的线性组合。其次非零非单位元素若不可约分解，就找到两个非单位因子，它们范数均严格小于原范数，按范数归纳可分解成不可约元。最后若不可约元 $\pi$ 整除 $ab$ 但不整除 $a$，则 $\gcd(\pi,a)$ 为单位，从 Bezout 线性组合 $u\pi+va=1$ 同乘 $b$ 得 $\pi\mid b$。因此不可约元皆为素元，逐步消去相伴的素因子即给唯一分解（只差单位和排列）。这使后续的约数计数不需假定更深的素数在三角格中的分类。

## 99.3 范数表示数的统一约数估计

设
$$
R(H)=\#\{z\in\mathcal R:\mathcal N(z)=H\},\qquad H\in\mathbb N_{>0}.
$$
因为 $z\bar z=H$，每个范数为 $H$ 的元素均是环内正整数 $H$ 的约数。写普通整数的唯一分解 $H=\prod_{p}p^{e_p}$（$p$ 为正素数）。在 $\mathcal R$ 中，$\mathcal N(p)=p^2$。对环中的不可约分解 $p=\zeta\prod_{\ell}\pi_\ell$（含重数），各 $\mathcal N(\pi_\ell)$ 是大于一且整除 $p^2$ 的正整数，所以只能是 $p$ 或 $p^2$。由范数乘积为 $p^2$，因子总数至多为二。也就是说每个普通素数至多分出两个环的非相伴素因子，每一个在 $p^{e_p}$ 中的指数不超过 $2e_p$。不同普通素数的环素因子不可能相伴，因为同一个范数不可能既是正素数 $p$ 或 $p^2$ 又是不同素数 $p'$ 或其平方。由环唯一分解，$H$ 的环约数至多有
$$
6\prod_{p}(2e_p+1)^2
\le6\prod_p(e_p+1)^4=6\,\tau(H)^4
$$
个（六个单位及每个指数的独立范围），其中 $\tau(H)$ 是普通正约数数目，使用 $2e+1\le(e+1)^2$。该界虽然粗，但足够得到任意小幂损失，无需精确区分普通素数在环中的分裂类型。

对任意 $\eta>0$，普通约数界 $\tau(H)\le C_\eta H^\eta$ 有一个初等证明。选阈值 $P$ 使 $p^\eta\ge2$ 对所有普通素数 $p\ge P$ 成立，由 $e+1\le 2^e$ 对 $e\ge0$ 得 $e+1\le p^{\eta e}$。对于有限个 $p<P$，序列 $(e+1)p^{-\eta e}$ 有有限上确界 $C_{\eta,p}$，因为指数增长支配线性增长。乘这些有限上确界即可得到 $C_\eta$。因此对于任意 $\epsilon>0$，
$$
\boxed{R(H)\le C_\epsilon H^\epsilon}
$$
（对约数界取指数 $\eta=\epsilon/4$ 即可）。这个论证是统一于每个正整数 $H$ 的上界，并未计算精确的表示数公式。

## 99.4 周期 Schrödinger 六阶 Strichartz

**定理。** 对每个 $\epsilon>0$，存在常数 $C_\epsilon$，使任意频段 $|n|\le N$、$N\ge1$ 的序列 $a$ 满足
$$
\boxed{\|U_a\|_{L^6(\mathbb T^2)}\le C_\epsilon N^\epsilon\|a\|_{\ell^2}.}
$$
证明：对每个非空共振类，99.1 给 $H=0$ 仅有一项；若 $H>0$，$r_N(s,E)\le R(H)\le C_\eta H^\eta\le C'_\eta N^{2\eta}$。因此 $\sup_{s,E}r_N(s,E)\le C''_\eta N^{2\eta}$。由第98章对每个共振类的 Cauchy–Schwarz 及 Parseval，
$$
\|U_a\|_6^6\le C''_\eta N^{2\eta}\|a\|_2^6
$$
取 $6$ 次根，令 $\eta=3\epsilon$，得 $N^\epsilon$ 因子的结论。证毕。

这一估计在增长尺度上显著改进第98章只用 $L^\infty$ 与 $L^4$ 插值获得的 $N^{1/6}$。但任意小正幂 $N^\epsilon$ 的估计不等于一个独立于 $N$ 的统一常数：$C_\epsilon$ 可随 $\epsilon\downarrow0$ 变大。上述证明既不提供 $\epsilon=0$ 的结论，也没有证明哪种对数损失为最佳。

## 99.5 一般频带平移与高阶矩推论

若频带不是以零为中心，而支撑在某整数 $n_0$ 附近 $|n-n_0|\le N$，设 $b_k=a_{k+n_0}$。则
$$
U_a(x,t)=e^{i(n_0x+n_0^2t)}U_b(x+2n_0 t,t).
$$
左侧与右侧的指数因子模一，而 $(x,t)\mapsto(x+2n_0t,t)$ 为环面的保测自同构（对固定 $t$ 只是空间圆周平移），故全部混合时空同指数范数不变。$\|a\|_2=\|b\|_2$，所以六阶界只依赖频带宽度，不依赖中心频率。

又由归一化测度及 Hölder 插值，对 $4\le p\le6$，$1/p=(1-\theta)/4+\theta/6$，有
$$
\|U_a\|_p\le\|U_a\|_4^{1-\theta}\|U_a\|_6^\theta
\le 2^{(1-\theta)/4}C_\epsilon^\theta N^{\theta\epsilon}\|a\|_2.
$$
若 $p\ge6$ 有限，则 $\|U_a\|_p^p\le\|U_a\|_\infty^{p-6}\|U_a\|_6^6$，代入一致界给
$$
\|U_a\|_p\le C_{p,\epsilon} N^{1/2-3/p+\epsilon}\|a\|_2.
$$
严格地从六阶取更小或任意指定的正指数损失即可得到此表述，而且 $N\ge1$ 时 $2N+1\le3N$。这些推论只说明相应上界，未同时提供匹配下界。尤须区分：本章使用的是整个时空环面上的正交整数计数，不能未经分析就用同一个证明替代实空间的连续 $TT^*$ 色散估计。

## 习题

<div data-mb-exercise="ch99-ex01">

将三频率共振转换为 $u^2-uv+v^2=H$，核对恢复三元组的附加同余条件、$H=0$ 情形及 $H$ 的频率上界。

</div>
<div data-mb-exercise="ch99-ex02">

证明 Eisenstein 整数范数的乘法性、六个单位及 Euclidean 除法，并说明为何得到唯一素因子分解。

</div>
<div data-mb-exercise="ch99-ex03">

不使用普通素数的精确分裂分类，证明范数表示数 $R(H)\le6\tau(H)^4$，并推导任意小幂的统一约数界。

</div>
<div data-mb-exercise="ch99-ex04">

用共振计数和 Parseval/Cauchy–Schwarz 证明周期六阶 $N^\epsilon$ 估计，解释为什么不能令 $\epsilon=0$ 直接得到统一常数。

</div>
<div data-mb-exercise="ch99-ex05">

证明整数中心频带的保测平移关系，并推出 $4\le p\le6$ 及 $p\ge6$ 时的时空矩上界。

</div>

[本章习题解答](SOLUTIONS.md#第九十九章)
