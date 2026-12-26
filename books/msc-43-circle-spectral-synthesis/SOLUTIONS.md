# 习题解答

## 第一章　平移不变空间怎样由频率决定

<div data-mb-solution="circle-synthesis-01-01-answer" data-mb-for="circle-synthesis-01-01">

**1.1** 写 $s_j=j\pi/2$。对整数 $n$，用 $\tfrac14\sum_{j=0}^3 e^{-ins_j}T_{s_j}f$ 作离散平均。某个原频率 $k$ 在这个平均下乘以 $\tfrac14\sum_j e^{i(k-n)s_j}$，当 $k\equiv n\pmod4$ 时为一，否则为零。原频率 $0,1,-2$ 属于不同余数类，所以对 $n=0,1,-2$ 分别得到 $1,2e_1,-3e_{-2}$。每个平移只含这三个频率，而这三个单频函数均可由平移线性组合得到。因此闭张成恰为 $\operatorname{span}\{1,e_1,e_{-2}\}$，它是有限维闭空间。

</div>

<div data-mb-solution="circle-synthesis-01-02-answer" data-mb-for="circle-synthesis-01-02">

**1.2** 若 $T_{2\pi/m}f=f$，则 $(e^{2\pi i n/m}-1)\widehat f(n)=0$。因 $e^{2\pi i n/m}=1$ 恰当 $m$ 整除 $n$，只有 $m\mathbb Z$ 上的系数可非零。反过来，若频率都在 $m\mathbb Z$，每个 Fejér 和 $\sigma_N f$ 都在 $T_{2\pi/m}$ 下不变。用平移等距性与 $\sigma_N f\to f$ 的范数收敛，得到 $T_{2\pi/m}f=f$。

</div>

<div data-mb-solution="circle-synthesis-01-03-answer" data-mb-for="circle-synthesis-01-03">

**1.3** 同时属于两个空间恰当系数在 $E$ 之外及在 $F$ 之外都为零，即交集是 $\mathcal S_X(E\cap F)$。二者的和包含 $E\cup F$ 中的全部单频函数，按谱综合，其范数闭包至少为 $\mathcal S_X(E\cup F)$。反向是因为和中的每个函数在 $E\cup F$ 之外为零，并且 $\mathcal S_X(E\cup F)$ 闭，故闭包恰为该空间。

</div>

<div data-mb-solution="circle-synthesis-01-04-answer" data-mb-for="circle-synthesis-01-04">

**1.4** 级数一致绝对收敛，因此可逐项积分。其系数是 $\widehat f(n)=3^{-n}$ 对 $n\ge1$ 成立，且在其余频率为零。由引理 1.1，$3^{-7}e_7$ 可在平移闭张成中取得，乘以 $3^7$ 即得 $e_7$。由定理 1.2，闭张成中的每个函数在零频率及负频率的系数都为零，所以不含 $1$ 或 $e_{-7}$。

</div>

<div data-mb-solution="circle-synthesis-01-05-answer" data-mb-for="circle-synthesis-01-05">

**1.5** 当 $1\le n\le N$，$f-\sigma_Nf$ 的系数为 $\frac{n}{N+1}2^{-n}$，而当 $n>N$ 时仍为 $2^{-n}$。两部分系数都为非负，故由三角不等式，范数至多为系数之和，且在 $t=0$ 取得等号。有限和为

$$
\sum_{n=1}^N n2^{-n}=2-(N+2)2^{-N}.
$$

可由这个等式对 $N$ 归纳，或把和与其一半相减得到。再加上 $\sum_{n>N}2^{-n}=2^{-N}$，所以

$$
\|f-\sigma_N f\|_\infty
=\frac{2-(N+2)2^{-N}}{N+1}+2^{-N}
=\frac{2-2^{-N}}{N+1}.
$$

</div>

## 第二章　卷积所能生成的函数与端点限制

<div data-mb-solution="circle-synthesis-02-01-answer" data-mb-for="circle-synthesis-02-01">

**2.1** $f$ 在频率 $0$ 的系数为 $1$，在 $\pm1$ 的系数为 $1/2$，其他系数全为零。由推论 2.2，其闭理想是 $\operatorname{span}\{1,e_1,e_{-1}\}$。取 $h=2\sin t$，它的两个非零系数在卷积后各乘 $1/2$，所以 $h*f=\sin t$。而 $\cos(2t)$ 的系数只在 $\pm2$ 非零，因此不属于该闭理想。

</div>

<div data-mb-solution="circle-synthesis-02-02-answer" data-mb-for="circle-synthesis-02-02">

**2.2** 两个级数一致绝对收敛，频率集都恰为正整数。故 $g$ 属于 $f$ 生成的闭理想。若 $g=h*f$，则对每个 $n\ge1$ 有 $\widehat h(n)=(-1)^n$。但对任意 $h\in L^1$ 与 $\varepsilon>0$，可取三角多项式 $P$ 使 $\|h-P\|_1<\varepsilon$。在 $|n|$ 足够大时 $\widehat P(n)=0$，于是 $|\widehat h(n)|\le\|h-P\|_1<\varepsilon$。这说明 $\widehat h(n)\to0$，与所要求的系数矛盾。

</div>

<div data-mb-solution="circle-synthesis-02-03-answer" data-mb-for="circle-synthesis-02-03">

**2.3** 常函数 $1/2$ 给出距离上界 $1/2$。若连续函数 $v$ 满足 $\|v-f\|_\infty<1/2$，取一个数 $a$ 严格介于该范数与 $1/2$ 之间。则在 $f=0$ 的开半圆上，$|v|\le a$ 几乎处处，连续性使此界处处成立。同样在 $f=1$ 的开半圆上，$|v-1|\le a$ 处处成立。取两个开半圆逼近同一边界点，连续性会使边界值同时落在中心分别为 $0,1$、半径均为 $a$ 的两个闭圆盘内。两圆盘不相交，矛盾。所以距离恰等于 $1/2$。

</div>

<div data-mb-solution="circle-synthesis-02-04-answer" data-mb-for="circle-synthesis-02-04">

**2.4** 直接积分得 $\widehat f(0)=1/2$，且

$$
\widehat f(n)=\frac1{2\pi}\int_0^\pi e^{-int}\,dt
=\frac{1-(-1)^n}{2\pi i n}\qquad(n\ne0).
$$

因此非零系数恰在零频率和所有奇频率上。$\sigma_N f$ 只取其中 $|n|\le N$ 的频率，定理 2.3 的证明给 $\sigma_Nf\to f$ 的弱星收敛。若一个频率从每个近似多项式中都被排除，其系数在弱星极限中也为零，因此这些非零频率各自都是所需的。

</div>

<div data-mb-solution="circle-synthesis-02-05-answer" data-mb-for="circle-synthesis-02-05">

**2.5** 由定理 2.3，$V$ 恰是奇频率系数全零的函数空间。若 $T_\pi f=f$ 几乎处处，系数恒等式 $(-1)^n\widehat f(n)=\widehat f(n)$ 强迫所有奇频率为零。反过来，若只有偶频率，$\sigma_N f$ 的每个单频项都在 $T_\pi$ 下保持。由弱星收敛及平移的弱星连续性，有 $T_\pi f=f$ 作为 $L^\infty$ 中的元素，等价于几乎处处成立。

</div>
