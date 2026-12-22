# 第九章　Calderón–Zygmund 分解与 Hilbert 变换

若一个积分算子在 $L^2$ 上有界，能否估计它作用在只具有 $L^1$ 控制的函数时，输出超过给定阈值的区域？直接用平方积分可能无从下手。这里可以先把平均特别大的区间挑出来，在区间里把函数换成它的平均值。留下的函数同时具有 $L^1$ 和 $L^\infty$ 控制；被减掉的误差虽可能很大，却在各区间内积分为零。

本章先证明这套分解，再看怎样把局部的积分抵消转化为远处的估计。最后用第七章的 Plancherel 定理和一个可直接算出的乘子，完整验证 Hilbert 变换的例子。

## 9.1 在二进区间上把大平均改回去

**定义 9.1（二进区间与平均）。** 对整数 $j,k$，二进区间是
$$
I=[k2^j,(k+1)2^j).
$$
它的长度为 $2^j$。每个二进区间有唯一的二进父区间，长度是原来的两倍。对一个有限长度、正长度区间 $I$，记 $\langle f\rangle_I=|I|^{-1}\int_I f$。使用半开区间是为了让每一点在每个尺度上恰落在一个区间中。任意两个二进区间若相交，较短者包含于较长者：较长区间的两端都在较短尺度的网格上，故它是这一尺度上整齐相接的区间之并。

**定理 9.2（实线的二进 Calderón–Zygmund 分解）。** 设 $f\in L^1(\mathbb R)$，$\lambda>0$。则存在两两不交的至多可数个二进区间 $I_j$，满足
$$
\lambda<\langle |f|\rangle_{I_j}\le2\lambda,\qquad
\sum_j |I_j|\le\frac{\|f\|_1}{\lambda}.
$$
令 $E=\bigcup_j I_j$，并定义
$$
g=f\mathbf1_{\mathbb R\setminus E}+\sum_j \langle f\rangle_{I_j}\mathbf1_{I_j},\qquad
b_j=(f-\langle f\rangle_{I_j})\mathbf1_{I_j}.
$$
则 $f=g+\sum_j b_j$，其中级数在 $L^1$ 中收敛，并且
$$
\|g\|_\infty\le2\lambda,\qquad
\|g\|_1\le\|f\|_1,\qquad
\|g\|_2^2\le2\lambda\|f\|_1,\qquad
\int b_j=0,\qquad
\sum_j\|b_j\|_1\le2\|f\|_1 .
$$
若 $f$ 还在 $L^2$ 中，则 $\sum_j b_j$ 也在 $L^2$ 中收敛。区间族为空时，各空和取零。

**证明。** 从所有满足 $\langle |f|\rangle_I>\lambda$ 的二进区间中取包含关系下的极大者。每个符合条件的区间都包含在这样的极大区间中：沿父区间逐级向上，长度趋于无穷，平均不超过 $\|f\|_1/|I|$，所以符合条件的祖先最多只有有限个，从中连同原区间可选出最大的一个。极大者两两不交。它的父区间平均不超过 $\lambda$，父区间长度是它的两倍，所以它的平均不超过 $2\lambda$。对各极大区间的积分求和，得到长度界。

若 $x\notin E$，每个包含 $x$ 的二进区间的 $|f|$ 平均都不超过 $\lambda$。对几乎每个这样的 $x$，它是 $f$ 的 Lebesgue 点。沿包含 $x$ 且长度趋零的二进区间，平均绝对偏差趋零：长度为 $\ell$ 的区间包含于以 $x$ 为中心、半径 $\ell$ 的区间（不计端点），其平均绝对偏差不超过后者的两倍。由[第八章](08_maximal_functions_and_lebesgue_points.md)定理 8.7，$\langle |f|\rangle_I\to |f(x)|$，所以在 $E$ 外有 $|f|\le\lambda$ 几乎处处成立。区间内部的平均值满足 $|\langle f\rangle_{I_j}|\le\langle |f|\rangle_{I_j}\le2\lambda$。这给出 $g$ 的 $L^\infty$ 界；每个 $I_j$ 上用绝对值三角不等式给出 $g$ 的 $L^1$ 界，两者相乘得到平方积分界。

每个 $b_j$ 在 $I_j$ 外为零，积分为 $\int_{I_j} f-|I_j|\langle f\rangle_{I_j}=0$，且 $\|b_j\|_1\le2\int_{I_j}|f|$。相加得绝对 $L^1$ 可求和，由定义和区间互不重叠可知其和是 $f-g$。若 $f\in L^2$，则 $b=f-g\in L^2$；由于各 $b_j$ 的支撑互不重叠，第 $N$ 个部分和的平方误差为 $\int_{\cup_{j>N}I_j}|b|^2$，随 $N$ 趋于无穷而趋零，故也在 $L^2$ 中收敛。

## 9.2 零平均使远离区间时少掉首项

设 $I$ 中心为 $c$，长度为 $\ell>0$，$3I$ 指同中心、长度为 $3\ell$ 的开区间。若 $b$ 在 $I$ 外为零且 $\int b=0$，则对某些核 $K$，
$$
\int_I K(x,y)b(y)\,dy=\int_I\bigl(K(x,y)-K(x,c)\bigr)b(y)\,dy.
$$
当 $x$ 远离 $I$，只要核对第二个变量的变化可控制，右端往往比逐点估计 $|K(x,y)b(y)|$ 多一个衰减因子。

**定理 9.3（有核控制的 $L^2$ 算子获得弱型界）。** 设线性算子 $T:L^2(\mathbb R)\to L^2(\mathbb R)$ 的范数不超过 $A_2<\infty$。设 $K(x,y)$ 在 $x\ne y$ 上可测，并对常数 $C_0,C_1\ge0$ 满足
$$
|K(x,y)|\le\frac{C_0}{|x-y|},\qquad
|K(x,y)-K(x,c)|\le C_1\frac{|y-c|}{|x-c|^2}
\quad\text{若 }x\ne c,\ |y-c|\le\tfrac12|x-c|.
$$
假设对每个有限正长度区间 $I$ 和每个在 $I$ 外几乎处处为零的 $h\in L^2$，都有
$$
Th(x)=\int_I K(x,y)h(y)\,dy
\quad\text{对 }x\notin3I\text{ 几乎处处成立}.
$$
则对 $f\in L^1\cap L^2$ 及 $\lambda>0$，
$$
|\{x:|Tf(x)|>\lambda\}|
\le \left(3+8A_2^2+\frac{8C_1}{3}\right)\frac{\|f\|_1}{\lambda}.
$$
无需假设积分式对靠近支撑的 $x$ 也成立；相应的核积分在那里可能不绝对收敛。

**证明。** 按定理 9.2 在阈值 $\lambda$ 处分解 $f=g+\sum_j b_j$。记 $E^*=\bigcup_j 3I_j$，则 $|E^*|\le3\|f\|_1/\lambda$。用 Chebyshev 不等式及好部分的平方积分界，
$$
|\{|Tg|>\lambda/2\}|\le\frac4{\lambda^2}A_2^2\|g\|_2^2
\le8A_2^2\frac{\|f\|_1}{\lambda}.
$$
对单个 $b_j$，记 $I_j$ 的中心与长度为 $c_j,\ell_j$。若 $x\notin3I_j$，则 $|x-c_j|\ge3\ell_j/2$，而 $y\in I_j$ 给出 $|y-c_j|\le\ell_j/2$。$b_j$ 在 $L^1\cap L^2$，核的大小界使积分绝对收敛。利用 $\int b_j=0$ 和核的变化界，得到
$$
|Tb_j(x)|\le C_1\frac{\ell_j}{2|x-c_j|^2}\|b_j\|_1
\quad (x\notin3I_j\text{ 几乎处处}).
$$
在 $|x-c_j|\ge3\ell_j/2$ 上积分 $|x-c_j|^{-2}$ 得 $4/(3\ell_j)$，所以
$$
\int_{\mathbb R\setminus E^*}|Tb_j(x)|\,dx\le \frac{2C_1}{3}\|b_j\|_1 .
$$
令 $b=f-g$。定理 9.2 使 $\sum_j b_j\to b$ 于 $L^2$，故 $T(\sum_{j\le N}b_j)\to Tb$ 于 $L^2$。取一个几乎处处收敛的子列：可以让第 $k$ 项与极限的 $L^2$ 误差的平方至多为 $2^{-3k}$，再用 Chebyshev 估计使误差大于 $2^{-k}$ 的集合测度之和有限，尾部之并的测度遂趋零。由 Fatou 不等式和上面的逐项积分界，
$$
\int_{\mathbb R\setminus E^*}|Tb(x)|\,dx
\le \frac{2C_1}{3}\sum_j\|b_j\|_1
\le\frac{4C_1}{3}\|f\|_1 .
$$
所以 $E^*$ 外满足 $|Tb|>\lambda/2$ 的点集测度至多 $8C_1\|f\|_1/(3\lambda)$。若 $|Tf|>\lambda$，就至少落在 $|Tg|>\lambda/2$、$E^*$ 或 $E^*$ 外的 $|Tb|>\lambda/2$ 三个集合之一。相加得到定理。

## 9.3 实例：Hilbert 变换

**例 9.4（用 Fourier 乘子定义 Hilbert 变换）。** 令 $\operatorname{sgn}(\xi)$ 在正、负半轴分别为 $1,-1$，在 $0$ 为 $0$。对 $f\in L^2(\mathbb R)$ 定义
$$
Hf=\mathcal F^{-1}\bigl(-i\,\operatorname{sgn}(\xi)\mathcal F f\bigr),
$$
其中 $\mathcal F$ 是[第七章](07_fourier_inversion_and_plancherel.md)的 $L^2$ Fourier 变换。Hilbert 变换 $H$ 在 $L^2$ 上等距，在 $L^1\cap L^2$ 上满足定理 9.3 的弱型界。下面验证它的积分核，而不是把乘子与奇异积分的等价当作先验结论。

对 $0<\varepsilon<R<\infty$，令
$$
k_{\varepsilon,R}(u)=\frac1{\pi u}\mathbf1_{\{\varepsilon<|u|<R\}}(u),
$$
并置它在 $u=0$ 的值为零。它可积。由正负半轴的换元，得
$$
\widehat k_{\varepsilon,R}(\xi)
=-\frac{2i}{\pi}\int_\varepsilon^R\frac{\sin(2\pi \xi u)}u\,du .
$$
这一族乘子统一有界：对 $\xi\ne0$，换成变量 $s=2\pi|\xi|u$，只需估计任一子区间上 $\sin s/s$ 的积分。在 $0<s\le1$ 的部分，积分的绝对值至多 $1$；当下限 $B\ge1$ 时，分部积分得到对每个 $D>B$ 都有 $|\int_B^D\sin s/s\,ds|\le2/B$。当 $\xi=0$，乘子值为零。

为了得到极限的精确常数，对 $q>0$ 令 $J(q)=\int_0^\infty e^{-qs}\sin s/s\,ds$。对 $q$ 求导可由局部的指数主项支配，结果是 $J'(q)=-\int_0^\infty e^{-qs}\sin s\,ds=-1/(1+q^2)$；最后一个积分等于 $\int_0^\infty e^{-(q-i)s}\,ds$ 的虚部。又 $|J(q)|\le1/q$，所以 $J(q)\to0$ 当 $q\to\infty$，从而 $J(q)=\int_q^\infty(1+v^2)^{-1}\,dv$。当 $q\downarrow0$ 时，这个式子趋于 $\pi/2$。它也是未加权积分的值：对任意 $q\ge0$，在 $[B,D]$ 上对 $\sin s$ 分部积分，$e^{-qs}/s$ 为递减函数，故尾积分的绝对值至多 $2e^{-qB}/B\le2/B$，对 $q$ 一致；固定有限区间上的收敛则由支配收敛。因此普通广义积分 $\int_0^\infty\sin s/s\,ds=\pi/2$。代回乘子公式，得到
$$
\widehat k_{\varepsilon,R}(\xi)\longrightarrow-i\,\operatorname{sgn}(\xi)
\quad(\varepsilon\downarrow0,\ R\uparrow\infty)
$$
对每个 $\xi$ 成立。

由第七章习题 7.4 的 $L^2$ 卷积关系及 Plancherel，对任意 $f\in L^2$，
$$
f*k_{\varepsilon,R}\longrightarrow Hf\quad\text{于 }L^2 .
$$
其证明是乘子逐点收敛又统一有界，故乘以 $\mathcal F f$ 后在 $L^2$ 中由支配收敛成立。极限乘子在零测集 $\{0\}$ 外的模是 $1$，所以 $H$ 在 $L^2$ 上等距。

若 $h$ 在某个有限区间 $I$ 外为零，$h\in L^2$ 也使它属于 $L^1$。对每个 $x\notin3I$，$|x-y|$ 在 $y\in I$ 时有正的下界和有限的上界，所以在 $\varepsilon$ 足够小、$R$ 足够大时，
$$
(h*k_{\varepsilon,R})(x)=\frac1\pi\int_I\frac{h(y)}{x-y}\,dy .
$$
取 $\varepsilon=1/n$、$R=n$（$n\ge2$），用 $L^2$ 收敛的几乎处处子列，可知上式右端正是 $Hh$ 在 $3I$ 外的几乎处处表示。于是定理 9.3 的核是 $K(x,y)=1/[\pi(x-y)]$，大小常数 $C_0=1/\pi$；在 $|y-c|\le |x-c|/2$ 时，$|x-y|\ge|x-c|/2$，故
$$
|K(x,y)-K(x,c)|
=\frac{|y-c|}{\pi|x-y||x-c|}
\le \frac2\pi\,\frac{|y-c|}{|x-c|^2}.
$$
取 $A_2=1$、$C_1=2/\pi$ 应用定理即可。这里得到的是 $L^2$ 截断极限与弱端点估计，并没有据此声称任意 $L^1$ 输入的截断积分都逐点收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1（找出极大的区间）。** 取 $f=3\mathbf1_{[0,1)}$、$\lambda=1$。求定理 9.2 中全部极大二进区间，写出 $g$ 与 $b=\sum_j b_j$，并分别计算 $\|g\|_1$、$\|g\|_2^2$、$\|b\|_1$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2（多抵消一项，多衰减一阶）。** 设区间 $I$ 的中心为 $c$、长度为 $\ell>0$，$b\in L^1$ 在 $I$ 外为零，而且
$$
\int_I b(y)\,dy=0,\qquad \int_I (y-c)b(y)\,dy=0.
$$
证明当 $|x-c|\ge3\ell/2$ 时，
$$
\left|\frac1\pi\int_I\frac{b(y)}{x-y}\,dy\right|
\le \frac{\ell^2\|b\|_1}{2\pi |x-c|^3}.
$$
进而给出在 $|x-c|\ge R\ell$（$R\ge3/2$）上的绝对值积分的显式上界。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3（Hilbert 变换两次）。** 对 $L^2$ 中的 Hilbert 变换 $H$，证明 $H^2=-I$，并证明它是斜自伴的，即 $\langle Hf,g\rangle=-\langle f,Hg\rangle$ 对所有 $f,g\in L^2$ 成立。内积约定为 $\langle f,g\rangle=\int f\overline g$。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4（一个简单输入，就看见强 $L^1$ 的失败）。** 令 $f=\mathbf1_{[0,1]}$。用例 9.4 中的截断卷积，证明 $Hf$ 在 $x\ne0,1$ 处的一个代表为
$$
\frac1\pi\log\left|\frac{x}{x-1}\right|.
$$
再证明 $Hf\notin L^1$，同时说明这与定理 9.3 并不矛盾。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5（弱端点如何延拓到整个 $L^1$）。** 设线性算子 $T$ 在 $L^1\cap L^2$ 上满足 $|\{|Tf|>\lambda\}|\le C\|f\|_1/\lambda$，其输出是几乎处处有限的可测函数。证明它唯一延拓为整个 $L^1$ 上取值于可测函数等价类的线性映射，仍满足同一不等式，且对于 $L^1$ 收敛的输入列，输出在测度中收敛。可以先选一个 $L^1$ 逼近子列，使相邻输出之差在除了总测度可求和的一列集合外绝对可求和。

</div>
