# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在命题 1.2 的公式中取 $r=0$。当 $n\ge1$ 时，初值项为零，和式中只有 $k=n-1$ 的项带的是零次幂。这一项的系数为 $1$，所以
$$
a_n=b_{n-1}=(-1)^{n-1}(n+1)\qquad(n\ge1).
$$
因此从 $a_0$ 到 $a_4$ 依次为 $-3,2,-3,4,-5$。把初值改为 $5$ 后，只有 $a_0$ 改变；每个 $n\ge1$ 的项仍由同一个 $b_{n-1}$ 决定。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由命题 1.2，对 $n\ge1$，
$$
a_n=3\cdot2^n+\sum_{k=0}^{n-1}2^{n-1-k}2^k
=3\cdot2^n+n2^{n-1}
=2^n\left(3+\frac n2\right).
$$
中间的和共有 $n$ 项，每项都等于 $2^{n-1}$。最后的表达式在 $n=0$ 时给出 $3$，所以它对所有 $n\in\mathbb{N}_0$ 都成立。

再用原递推计算：
$$
c_{n+1}=\frac{2a_n+2^n}{2^{n+1}}=c_n+\frac12.
$$
因此 $c_{n+1}-c_n=\tfrac12$。又因为 $c_0=3$，由命题 1.4 的 $r=1$ 情形可得 $c_n=3+n/2$。乘回 $2^n$，得到同一个通项。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 把前两次更新相减，消去常输入 $b$：
$$
a_2-a_1=r(a_1-a_0).
$$
给定的数据满足 $a_2-a_1=-1$、$a_1-a_0=3$，所以 $r=-\tfrac13$。再由 $a_1=ra_0+b$ 得 $b=\tfrac{13}{3}$。这两个参数确实给出 $ra_0+b=4$ 和 $ra_1+b=3$，所以数据与递推相容。由于 $|r|=\tfrac13<1$，由命题 1.6，
$$
\lim_{n\to\infty}a_n=\frac{13/3}{1+1/3}=\frac{13}{4}.
$$

若前三项都是 $4$，前两次更新给出的是同一个条件 $4=4r+b$，所以必有 $b=4(1-r)$。反过来，任取 $r\in\mathbb{R}$ 并令 $b=4(1-r)$，则 $4r+b=4$。由定义 1.5，恒为 $4$ 的序列满足递推，且由命题 1.2，它是以 $4$ 为初值的唯一解。因此所有可行参数恰为 $(r,4(1-r))$，其中 $r\in\mathbb{R}$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 若 $|r|<1$，命题 1.6 对每个实初值 $A$ 都适用，并且给出同一个极限 $L=b/(1-r)$。

反过来，假设所有初值的解都趋于同一个实数 $L$。记初值为 $1$ 和 $0$ 的解分别为 $(u_n)$ 和 $(v_n)$。这两个解的输入相同，由命题 1.2，把通项相减时输入对应的和式逐项抵消，所以
$$
u_n-v_n=r^n\qquad(n\in\mathbb{N}_0).
$$
由于 $|u_n-v_n|\le |u_n-L|+|v_n-L|$，左侧必须趋于零。但若 $|r|\ge1$，则每个 $n\in\mathbb{N}_0$ 都有 $|r^n|\ge1$，与此矛盾。因此 $|r|<1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 连续使用两次递推，并注意 $(-1)^{n+1}=-(-1)^n$，得到
$$
a_{n+2}=\tfrac12\bigl(\tfrac12a_n+(-1)^n\bigr)+(-1)^{n+1}
=\tfrac14a_n-\tfrac12(-1)^n.
$$
记 $u_m=a_{2m}$、$v_m=a_{2m+1}$。对每个 $m\in\mathbb{N}_0$，
$$
u_{m+1}=\tfrac14u_m-\tfrac12,\qquad
v_{m+1}=\tfrac14v_m+\tfrac12,
$$
其中 $u_0=A$、$v_0=\tfrac12 A+1$。这两个递推都是常输入递推，而且 $|\tfrac14|<1$，所以由命题 1.6，
$$
\lim_{m\to\infty}u_m=\frac{-1/2}{1-1/4}=-\frac23,\qquad
\lim_{m\to\infty}v_m=\frac{1/2}{1-1/4}=\frac23.
$$
原序列若有有限极限，则它充分靠后的项都应接近同一个数，因而这两个子序列必须有相同的极限。它们的极限不同，所以原序列不收敛。这不违反命题 1.6：原递推的输入每一步都变号，并不是常输入。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解**　特征多项式为 $z^2-z-2=(z-2)(z+1)$，有两个不同的非零根 $2,-1$。记 $u_0=x,\ u_1=y$，由命题 2.4，
$$
u_n=C\,2^n+D(-1)^n,\qquad
C=\frac{x+y}{3},\quad D=\frac{2x-y}{3}.
$$
特别地，$x=1,\ y=0$ 时，$u_n=\frac13\,2^n+\frac23(-1)^n$。对一般初值，若 $C=0$，则 $|u_n|=|D|$，数列有界；若 $C\ne0$，则
$$
|u_n|\ge |C|\,2^n-|D|\longrightarrow+\infty,
$$
数列无界。所以所求的所有初值对是 $(x,-x)$，其中 $x\in\mathbb R$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解**　特征多项式为 $z^2+4z+4=(z+2)^2$，有非零二重根 $-2$。由命题 2.7，所有实解都形如 $u_n=(C+Dn)(-2)^n$。由 $u_0=2$ 得 $C=2$，而 $u_3=8$ 给出 $-8(2+3D)=8$，所以 $D=-1$。这一组系数确实给出满足所给两项的解，而且没有其他系数可选。因此
$$
u_1=-2,\qquad u_n=(2-n)(-2)^n\quad(n\ge0).
$$
因 $(-2)^n$ 从不为零，故仅在 $n=2$ 时有 $u_n=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解**　特征多项式为 $z^2+\frac14$，根为 $\pm i/2$。在命题 2.6 中取 $\rho=\frac12,\ \theta=\frac{\pi}{2}$。由 $u_0=1$ 得 $C=1$，再由 $u_1=1$ 得 $\frac12D=1$。故
$$
u_n=2^{-n}\left(\cos\frac{n\pi}{2}+2\sin\frac{n\pi}{2}\right).
$$
乘上 $2^n$ 后，所得数列按 $1,2,-1,-2$ 重复：下标加 $4$ 时，角度增加 $2\pi$。前三个正下标处的值都不等于第零项，因而 $1,2,3$ 都不是周期，最小正周期为 $4$。

另一方面，$|u_n|\le2\cdot 2^{-n}$，故 $u_n\to0$。若原数列有正整数周期 $T$，则对每个非负整数 $k$ 都有 $u_{kT}=u_0=1$，与趋于零矛盾。因此原数列不具有周期。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解**　在 $n=0,1$ 处使用式 (2.1)，可知所求初值对必须满足
$$
a u_1+b u_0=s,\qquad a s+b u_1=t.
$$
这两个条件也充分：由命题 2.2，任一满足它们的初值对都给出唯一实解，递推的头两步恰好给出 $u_2=s,\ u_3=t$。

- 若 $b\ne0$，先由第二式得 $u_1=(t-a s)/b$，再由第一式得 $u_0=(s-a u_1)/b$。对任意 $s,t$ 都恰有一个解。
- 若 $b=0,\ a\ne0$，必须有 $t=a s$。条件不成立时无解；成立时，$u_1=s/a$ 而 $u_0$ 任意，故有无穷多个解，初值对为 $(x,s/a)$，其中 $x\in\mathbb R$。
- 若 $a=b=0$，两个条件变为 $s=t=0$。不满足时无解；满足时两个初值都任意，故有无穷多个解。

后两种情形也分别对应命题 2.9 中的单零根和二重零根。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解**　特征多项式为 $(z-r)(z-s)$。当 $rs\ne0,\ r\ne s$ 时，命题 2.4 适用，代入初值 $0,1$ 得
$$
U_n(r,s)=\frac{r^n-s^n}{r-s}.
$$
前两项是 $U_0=0,\ U_1=1$。对 $n\ge2$，幂差因式分解给出
$$
\frac{r^n-s^n}{r-s}
=r^{n-1}+\sum_{j=1}^{n-2} r^{n-1-j}s^j+s^{n-1}.
$$
当 $n=2$ 时中间的和为空，右端就是 $r+s$。右端是一个不含分母的多项式。另一方面，从常数 $U_0,U_1$ 出发，递推只对参数和先前的项做加法、减法和乘法，所以归纳可知每个 $U_n(r,s)$ 都是多项式，因而连续。任意参数对都可以用两个坐标非零且不同的参数对逼近：先在第一个坐标附近选一个非零数，再在第二个坐标附近避开零和第一个数。两边在这些参数对上相等，由连续性，右端也给出所有其余参数对的 $U_n$。

若 $r=s\ne0$，对 $n\ge2$，右端的 $n$ 项各等于 $r^{n-1}$，所以 $U_n=n r^{n-1}$。加上 $U_0=0,\ U_1=1$，这正是命题 2.7 中取 $C=0,\ D=1/r$ 所得的解。若 $r=s=0$，对 $n\ge2$，多项式中的每一项都含有至少一个正次幂，所以 $U_n=0$。连同前两项，所得数列是 $(0,1,0,0,\ldots)$，与命题 2.9 的二重零根情形一致，全程不需要使用 $0^0$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 记 $U_j=U_j^h$。由于 $h=1/4$，将 $U_0=U_4=0$ 代入定义 3.1 的方程，得到
$$
2U_1-U_2=\frac1{16},\qquad
2U_2-U_1-U_3=-\frac1{16},\qquad
2U_3-U_2=\frac1{16}.
$$
由第一式和第三式，$U_1=U_3=(U_2+1/16)/2$。代入第二式，得到 $U_2-1/16=-1/16$，因而 $U_2=0$。所以
$$
U^h=(0,1/32,0,1/32,0),\qquad \|U^h\|_\infty=1/32.
$$
所有节点值都非负，但 $(A_hU^h)_2=-1$。因此题中的逆向推断不成立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 因为 $v_0=v_N=0$，从两端分别将相邻差相加，得到
$$
v_j=h\sum_{i=1}^{j}(D_hv)_i
=-h\sum_{i=j+1}^{N}(D_hv)_i .
$$
对内点 $j$，分别用柯西–施瓦茨不等式，并注意左侧总长度为 $jh=x_j$，右侧总长度为 $(N-j)h=L-x_j$，可得
$$
\frac{|v_j|^2}{x_j}\le h\sum_{i=1}^{j}|(D_hv)_i|^2,\qquad
\frac{|v_j|^2}{L-x_j}\le h\sum_{i=j+1}^{N}|(D_hv)_i|^2.
$$
相加后，右端等于 $E_h(v)$，左端等于 $L|v_j|^2/[x_j(L-x_j)]$，这就得到内点所需的界。两个端点处，所需不等式的两边都为零。

由于 $x_j(L-x_j)/L\le L/4$，有 $\|v\|_\infty^2\le (L/4)E_h(v)$。对 $U^h\in V_h$，引理 3.3 与 $A_hU^h=f^h$ 给出
$$
E_h(U^h)=h\sum_{j=1}^{N-1}U_j^h f_j
\le \|U^h\|_\infty\,h\sum_{j=1}^{N-1}|f_j|.
$$
若 $\|U^h\|_\infty=0$，所求界已经成立。否则将两式合用，再除以 $\|U^h\|_\infty$，得到 $\|U^h\|_\infty\le (L/4)h\sum_{j=1}^{N-1}|f_j|$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 令 $w=V^h-U^h$。由于两组解都有零边界，$w\in V_h$，且 $A_hw=g^h-f^h$ 的各分量都非负。由命题 3.5，所有节点上都有 $w_j\ge0$。

若某个内点 $k$ 满足 $w_k=0$，则
$$
0\le (A_hw)_k=-\frac{w_{k-1}+w_{k+1}}{h^2}.
$$
由于两个邻点值都非负，它们只能同时为零。任何一个新得到的零值只要在内点，就可用同一论证继续向外推。在有限的节点链上，这会使全部内点值为零。加上端点本来就是零，得到 $w=0$，于是 $g^h-f^h=A_hw=0$，与至少有一处分量严格增大矛盾。因此每个内点都有 $w_j>0$。端点处两组解按边界条件同为零，只能取等号。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 固定一个内点，简记 $x=x_j$。因为 $x-h,x+h\in[0,L]$ 且 $u$ 有连续的二阶导数，两次使用微积分基本定理可得
$$
\begin{aligned}
u(x+h)-2u(x)+u(x-h)
&=\int_0^h \bigl(u'(x+t)-u'(x-t)\bigr)\,dt\\
&=\int_0^h\int_{-t}^{t}u''(x+s)\,ds\,dt .
\end{aligned}
$$
由于 $\int_0^h 2t\,dt=h^2$ 且 $f(x)=-u''(x)$，定义 3.8 中的残差满足
$$
\tau_j^h=-\frac1{h^2}\int_0^h\int_{-t}^{t}
\bigl(u''(x+s)-u''(x)\bigr)\,ds\,dt .
$$
积分中 $|s|\le h$，所以被积函数的绝对值不超过 $\omega(h)$。积分区域的面积为 $h^2$，故 $|\tau_j^h|\le\omega(h)$，对所有内点取最大值便得所求界。

连续函数 $u''$ 在紧区间 $[0,L]$ 上一致连续，因此 $\omega(h)\to0$，格式一致。采样值和离散解都满足零边界，故 $e^h\in V_h$；只用线性性和离散方程就能得到式 (3.2)，不需要四阶导数。由命题 3.7，
$$
\|e^h\|_\infty\le \frac{L^2}{8}\omega(h)\longrightarrow0,
$$
故网格解收敛。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 精确的离散解为零：零网格函数满足方程，并由命题 3.4 知道解唯一。取
$$
W_j^h=\frac{x_j(1-x_j)}2,\qquad 0\le j\le N.
$$
它满足零边界。由命题 3.7 证明中的二次式计算，$A_hW^h=\mathbf 1$，所以 $\rho^h=h^2\mathbf 1$，$\|\rho^h\|_\infty=h^2\to0$。然而每当 $N$ 为偶数时，中点就是一个节点，$\|W^h\|_\infty=1/8$。因此它与零解的差不趋于零。

对任意候选 $W^h\in V_h$，把它看作右端为 $A_hW^h$ 的离散解。命题 3.7 在 $L=1$ 时给出
$$
\|W^h\|_\infty\le \frac18\|A_hW^h\|_\infty
=\frac1{8h^2}\|\rho^h\|_\infty.
$$
改用乘过 $h^2$ 的残差后，估计系数随 $h\to0$ 而增大，因而 $\|\rho^h\|_\infty\to0$ 本身不能使右端趋零。在所构造的例子中，未乘 $h^2$ 的残差始终为 $\mathbf 1$，并没有变小。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 由定义 4.1，前向差分与内点二阶差分分别为
$$
D^+u=(2,-4),\qquad D^+v=(2,4),\qquad
(\Delta_h u)_1=-12,\qquad(\Delta_h v)_1=4.
$$
按定义 4.3，$u$ 的两端外向差分为 $(-2,-4)$，$v$ 的为 $(-2,4)$。因此需要的三个和为
$$
\begin{aligned}
h\sum_{i=0}^{1}(D^+v)_i(D^+u)_i
&=\tfrac12(4-16)=-6,\\
\sum_{j\in\{0,2\}}v_j(\partial_\nu u)_j
&=0\cdot(-2)+3\cdot(-4)=-12,\\
\sum_{j\in\{0,2\}}u_j(\partial_\nu v)_j
&=1\cdot(-2)+0\cdot4=-2.
\end{aligned}
$$
第一式 (4.3) 的左端是 $\tfrac12\cdot1\cdot(-12)=-6$，右端是 $-(-6)-12=-6$。第二式 (4.4) 的左端是 $\tfrac12[1\cdot(-12)-2\cdot4]=-10$，右端是 $-12-(-2)=-10$。两式分别相符。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 根据定义 4.1，代入 $u_0=\alpha$ 和 $u_2=\beta$ 后，唯一的内点方程等价于
$$
\left(\frac{2}{h^2}+c_1\right)u_1=f_1+\frac{\alpha+\beta}{h^2}.
$$
若 $c_1\ne-2/h^2$，则 $u_1$ 唯一等于右端除以左端系数。若 $c_1=-2/h^2$ 而右端不为零，则无解；若 $c_1=-2/h^2$ 且 $f_1=-(\alpha+\beta)/h^2$，则任意实数 $u_1$ 都满足方程，因而有无穷多个解。

特别地，取 $\alpha=\beta=f_1=0$，失去唯一性的系数恰为 $c_1=-2/h^2$。此时每个 $u=(0,t,0)$ 都是解。它的能量为 $2t^2/h$，恰与 $hc_1t^2=-2t^2/h$ 抵消。这说明在定理 4.7 的证明中，若允许负系数，就不能再由两项之和为零推出能量为零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 记网格长度为 $L=Nh$，两端外向差分为 $g_0=(\partial_\nu u)_0$、$g_N=(\partial_\nu u)_N$。取 $v_i=1-i/N$ 时，所有边的斜率都是 $-1/L$，故由定义 4.1 和定义 4.3，$v$ 的内点二阶差分全为零，两端外向差分为 $1/L,-1/L$。又因 $v_0=1$、$v_N=0$，命题 4.4 的第二式给出
$$
-h\sum_{i=1}^{N-1}\left(1-\frac{i}{N}\right)f_i
=g_0-\frac{\alpha-\beta}{L}.
$$
取 $v_i=i/N$ 时，边斜率都是 $1/L$，内点二阶差分仍为零，两端外向差分为 $-1/L,1/L$。这次 $v_0=0$、$v_N=1$，所以同一恒等式给出
$$
-h\sum_{i=1}^{N-1}\frac{i}{N}f_i
=g_N-\frac{\beta-\alpha}{L}.
$$
移项即得
$$
\begin{aligned}
(\partial_\nu u)_0
&=\frac{\alpha-\beta}{L}
-h\sum_{i=1}^{N-1}\left(1-\frac{i}{N}\right)f_i,\\
(\partial_\nu u)_N
&=\frac{\beta-\alpha}{L}
-h\sum_{i=1}^{N-1}\frac{i}{N}f_i.
\end{aligned}
$$
两式相加时，端点值所给的两项抵消，两个权重逐点加成 $1$，所得正是式 (4.8) 的通量和。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 先设 $\kappa\ge 0$。若有两个解，它们的差 $w$ 满足齐次内点方程、$w_0=0$ 和 $(\partial_\nu w)_N=-\kappa w_N$。把齐次内点方程乘以 $hw_i$ 再求和，对 $w$ 使用由命题 4.4 得到的式 (4.5)。左端边界积因 $w_0=0$ 而消失，右端边界积是 $-\kappa w_N^2$，于是
$$
0=E_h(w)+h\sum_{i=1}^{N-1}c_iw_i^2+\kappa w_N^2.
$$
各项都非负，所以 $E_h(w)=0$。由零能量判据，$w$ 是常数列；由 $w_0=0$，这列数全为零，故至多有一个解。

再令 $c_i=f_i=0$、$\alpha=\gamma=0$。由定义 4.1，内点的 $\Delta_h u=0$ 意味着相邻两条边斜率相等，因此所有边斜率都是同一个实数 $s$。$N=1$ 时本来就只有一条边，也可用 $s$ 表示其斜率。由 $u_0=0$ 得 $u_i=sih$，右端条件化为
$$
s+\kappa sNh=s(1+\kappa Nh)=0.
$$
非零解要求 $s\ne 0$，故必须有 $\kappa=-1/(Nh)$。反过来，对这个负数，取 $s=1$ 所得的 $u_i=ih$ 满足全部方程且不是零列。这是唯一符合要求的负值。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 按定义 4.3，左端条件要求 $p_0=-g_0$。按定义 4.1，内点方程等价于
$$
p_i-p_{i-1}=-hf_i\quad(1\le i\le N-1).
$$
因此取
$$
p_i=-g_0-h\sum_{k=1}^i f_k\quad(0\le i\le N-1),\qquad
u_j=A+h\sum_{i=0}^{j-1}p_i\quad(0\le j\le N).
$$
第二个式子给出 $u_0=A$，并且逐边相减可得 $(D^+u)_i=p_i$。由 $p_i$ 的递推式，$(-\Delta_h u)_i=f_i$；左端外向差分为 $-p_0=g_0$。在最右边，由相容条件 (4.8)，
$$
p_{N-1}=-g_0-h\sum_{k=1}^{N-1}f_k=g_N,
$$
所以右端条件也成立。命题 4.9 说明任意两个解只差一个常数，而给定 $u_0=A$ 后这个差只能是零，故构造出的解唯一。

若 $N=1$，没有递推步骤，只有 $p_0=-g_0$，相容条件保证它也等于 $g_N$。构造直接给出 $u_0=A$、$u_1=A-hg_0$，满足两端条件。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 各边系数为正，两个零阶系数非负，所以可以使用命题 5.4。零列和 $u$ 的内点差分同为零，左端相等，而零列的右端值严格小于 $u_3$，故 $u_1,u_2>0$。再取常数列 $z_j=5$。对两个内点都有 $(Lz)_i=5c_i\ge0=(Lu)_i$，且 $u_0<z_0$、$u_3=z_3$。严格比较给出 $u_1,u_2<5$。

代入定义 5.1 的两个内点方程，得到
$$
3u_1-2u_2=0,\qquad -2u_1+4u_2=5.
$$
由第一式，$u_2=3u_1/2$。代入第二式得 $4u_1=5$，所以
$$
u_1=\frac54,\qquad u_2=\frac{15}{8}.
$$

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 记两个算子为 $L_c$ 和 $L_{\widetilde c}$。它们都有正的边系数和非负的零阶系数，命题 5.5 保证两个解都存在且唯一。

先在算子 $L_{\widetilde c}$ 下比较零列和 $\widetilde u$。零列的端点值和内点右端项均为零，不超过 $\widetilde u$ 的对应数据。由于数据不全为零，至少有一个端点或一个内点右端项的比较是严格的。由命题 5.4，$\widetilde u_i>0$ 对每个内点成立。

比较两解时，须先把它们放到同一个算子下。对每个内点，
$$
(L_c\widetilde u)_i
=(L_{\widetilde c}\widetilde u)_i-(\widetilde c_i-c_i)\widetilde u_i
=f_i-(\widetilde c_i-c_i)\widetilde u_i
\le f_i=(L_cu)_i.
$$
两解的端点相同，故对 $L_c$ 应用命题 5.4，得到 $\widetilde u\le u$。若在某个内点 $k$ 有 $\widetilde c_k>c_k$，则因 $\widetilde u_k>0$，该点的差分不等式严格。命题 5.4 的严格部分于是给出每个内点都有 $\widetilde u_i<u_i$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 令 $w=v-u$。由 $Lu=f$ 和题设，$|(Lw)_i|\le\varepsilon$；又有 $|w_0|,|w_N|\le\delta$。取
$$
b_j=\frac{x_j(1-x_j)}2,\qquad p_j=\delta+\varepsilon b_j.
$$
网格和边系数与例题 5.6 相同，故 $(Lb)_i=1+c_i b_i$。常数列 $\delta$ 的差分像在内点为 $c_i\delta$，所以
$$
(Lp)_i=c_i\delta+\varepsilon(1+c_i b_i)\ge\varepsilon,
\qquad p_0=p_N=\delta.
$$
因此 $w$ 和 $-w$ 的端点值都不超过 $p$ 的端点值，内点差分也都不超过 $Lp$。各边系数为正、各 $c_i\ge0$，由命题 5.4 两次比较得 $-p_j\le w_j\le p_j$。再用例题 5.6 中的 $b_j\le1/8$，即得所求两级上界。

取偶数 $N$，各 $c_i=0$，并令 $f=0$、$\alpha=\beta=0$，此时 $u=0$。取 $v_j=\delta+\varepsilon b_j$，则端点误差为 $\delta$，每个内点的差分余量为 $\varepsilon$。在 $j=N/2$ 处，$b_j=1/8$，于是 $|v_j-u_j|=\delta+\varepsilon/8$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 记 $M=\max_{0\le j\le N}u_j$。若 $M>\max\{u_0,u_N\}$，则取到 $M$ 的点必为内点。对任一个这样的内点 $i$，因为两条边的系数都非负且 $c_i=0$，有
$$
0\ge (Lu)_i=a_{i-1}(M-u_{i-1})+a_i(M-u_{i+1})\ge0.
$$
所以沿任一系数为正的邻边走一步，邻点仍取值 $M$。

若没有零系数边，从任一取到 $M$ 的内点逐步向左就能到达端点 $0$。若唯一的零系数边为 $(m,m+1)$，从下标不超过 $m$ 的取最大值点向左走，或从下标至少为 $m+1$ 的取最大值点向右走，所经边的系数都为正，最终分别到达端点 $0$ 或 $N$。无论哪种情形，都会有一个端点取值为 $M$，与反设矛盾。由于全网格最大值本来就不小于任一端点值，所求等式成立。

恰有一条零系数边的例子：取 $N=2$，$(a_0,a_1)=(0,1)$，$u=(0,1,1)$。唯一的内点满足 $(Lu)_1=0$，它取到了正的全局最大值 $1$，但 $u$ 不恒定。

恰有两条零系数边的例子：取 $N=3$，$(a_0,a_1,a_2)=(0,1,0)$，$u=(0,1,1,0)$。两条外侧边的贡献为零，中间边两端取值相等，贡献也为零。因此两个内点都满足 $(Lu)_i=0$，但全网格最大值为 $1$，而两个端点都是零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 记 $d=2+t$。由定义 5.1，把边界数据移到右端，得到
$$
\begin{pmatrix}d&-1\\-1&d\end{pmatrix}
\begin{pmatrix}u_1\\u_2\end{pmatrix}
=
\begin{pmatrix}f_1+\alpha\\f_2+\beta\end{pmatrix}.
$$
矩阵的行列式为 $d^2-1$。若 $d\ne\pm1$，它可逆，因而任意数据都有唯一解。若 $d=1$，取全零数据时，内点列 $(1,1)$ 是非零解；若 $d=-1$，全零数据也有非零内点解 $(1,-1)$。所以任意数据都有唯一解的范围是 $t\notin\{-3,-1\}$。

若 $t>-1$，则 $d>1$，逆矩阵为
$$
\frac1{d^2-1}\begin{pmatrix}d&1\\1&d\end{pmatrix},
$$
各项均为正。在比较问题中令 $w=u-v$。移项后，$w$ 的内点方程右端是 $((Lw)_1+w_0,(Lw)_2+w_3)$，两项都非正。乘以上述逆矩阵后，两项仍非正，所以 $w_1,w_2\le0$；两个端点也满足所需不等式。若 $t\le-1$，则取 $u=(0,1,1,0)$、$v=(0,0,0,0)$，有相等的端点值，且 $(Lu)_1=(Lu)_2=1+t\le0=(Lv)_1=(Lv)_2$，但两个内点都有 $u_i>v_i$。故比较恰在 $t>-1$ 时成立。

当 $-1<t<0$ 时，取 $u_0=u_3=1$ 和 $u_1=u_2=1/(1+t)$。代入得两个内点的差分值都为 $(1+t)/(1+t)-1=0$。然而两个内点值都大于 $1=\max\{0,u_0,u_3\}$，所以命题 5.2 的上界在这一范围内仍可能失效。比较原理在这里并没有失效：若想拿常数列 $v_j=1$ 来比较，它的内点差分值是 $t<0$，并不满足比较所需的 $Lu\le Lv$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　题解。** 由定理 6.2，解形如 $A e^{[0]}+B e^{[1]}+(C3^n)_{n\ge0}$。从 $u_2=2$ 得 $C=2/9$。前两项分别给出 $A=4-2/9=34/9$ 与 $B=-1-2/3=-5/3$，所以
$$
u_n=\frac{34}{9}1_{\{n=0\}}-\frac53 1_{\{n=1\}}+\frac29 3^n.
$$
改变 $u_0,u_1$ 而保持 $u_2$ 不动，只会调整两个脉冲系数，故 $n\ge2$ 的尾部不受影响。直接从递推 $u_{n+3}=3u_{n+2}$ 也能看出，生成尾部时用到的第一个值就是 $u_2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　题解。** $1$ 是单根，$\mathrm i,-\mathrm i$ 各为二重根。由定理 6.2，实解空间的一组基是
$$
1,\quad \cos(n\pi/2),\quad n\cos(n\pi/2),\quad
\sin(n\pi/2),\quad n\sin(n\pi/2).
$$
写 $u_n=A+(B+Cn)\cos(n\pi/2)+(D+Fn)\sin(n\pi/2)$。初值在 $n=0,4$ 分别给出 $A+B=2$、$A+B+4C=8$，所以 $C=3/2$。$n=2$ 给出 $A-B-2C=1$，解得 $A=3,B=-1$。再用 $n=1,3$ 得 $D+F=1,D+3F=5$，所以 $D=-1,F=2$。代入得
$$
u_n=3+\bigl(-1+\tfrac32 n\bigr)\cos(n\pi/2)+(-1+2n)\sin(n\pi/2).
$$

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　题解。** 方程的特征多项式为 $(z-1)(z-2)$，而输入的底数是 $3$，不是特征根。命题 6.3 中的重数 $s=0$、输入多项式次数 $d=1$，故用 $v_n=3^n(a+bn)$。代入左边并提出 $3^n$，余下
$$
9(a+b(n+2))-9(a+b(n+1))+2(a+bn)=2a+2bn+9b.
$$
与 $n+1$ 比较，得 $b=1/2,a=-7/4$。加上齐次解 $A+B2^n$，初值要求 $A+B=7/4$、$A+2B=15/4$，所以 $A=-1/4,B=2$。最终
$$
u_n=3^n(n/2-7/4)+2\cdot2^n-1/4.
$$

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　题解。** 对 $\Delta=E-I$，Pascal 恒等式给出 $\Delta\binom n\ell=\binom n{\ell-1}$（$\ell\ge1$）。因此
$$
\Delta^3\binom n3=1,\qquad
\Delta^3\binom n4=n.
$$
取 $u_n=\binom n3+2\binom n4$ 便得到输入 $2n+1$，而两个二项式在 $n=0,1,2$ 都为零，故已经满足初值，并由初值唯一性得到所求通项。$\binom n3/n^4\to0$；展开 $\binom n4=n(n-1)(n-2)(n-3)/24$，得 $u_n/n^4\to 2/24=1/12$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　题解。** 由 $P(z)=z^2-2z+1$，有 $G_0=1,G_1=2$，从 $n=2$ 起满足 $G_n-2G_{n-1}+G_{n-2}=0$。当 $n\ge0$ 时 $G_n=n+1$，可由代入和递推唯一性得到；负指标约定仍为零。命题 6.5 给出
$$
u_{n+2}=2G_{n-1}-G_{n-3}\qquad(n\ge0).
$$
因此 $u_0,u_1,u_2$ 为零，$u_3=2,u_4=4$。当 $n\ge3$，右边为 $2n-(n-2)=n+2$，故 $u_j=j$ 对 $j\ge5$ 成立。第二次脉冲是 $b_3$，它的贡献第一次出现于 $u_{3+2}=u_5$；它把原来只由第一脉冲产生的值 $6$ 减到 $5$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1　题解。** 若 $f$ 在一个开区间上有下界 $M$，在其中取点 $b$ 和 $\delta>0$，使 $|h|<\delta$ 时 $b\pm h$ 均在区间内。由 $f(b)\pm f(h)\ge M$，两边合起来给出 $|f(h)|\le f(b)-M$。因此它在零附近双侧有界。给定 $\varepsilon>0$，取正整数 $N$ 使 $(f(b)-M)/N<\varepsilon$。对 $|h|<\delta/N$，有 $|f(h)|=|f(Nh)|/N<\varepsilon$，所以 $f$ 在零点连续。由命题 7.2，$f(x)=f(1)x$。有理齐次性给出 $6=f(3/2)=(3/2)f(1)$，故 $f(x)=4x$，从而 $f(-7/4)=-7$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2　题解。** 非减且 $f(0)=0$ 给出 $c=f(1)\ge0$。固定任意 $x$，取有理数 $q_k\le x\le r_k$ 且 $r_k-q_k\to0$。由非减性和有理齐次性，
$$
c q_k=f(q_k)\le f(x)\le f(r_k)=c r_k.
$$
两端都趋于 $cx$，所以 $f(x)=cx$，不必预先假设连续性。另一方面，若加性函数在所有实数上非负，则 $f(x)\ge0$ 且 $f(-x)\ge0$；但 $f(-x)=-f(x)$，于是 $f(x)=0$ 对每个实数成立，不存在非零解。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3　题解。** 由命题 7.5，可测的 Jensen 解必为 $g(x)=cx+b$。两点给出 $c=(14-2)/(3-(-1))=3$，再由 $g(-1)=2$ 得 $b=5$，故 $g(x)=3x+5$。

若不假设可测，$h=g-g(0)$ 仍加性。对于题给有理数 $t$，$1-t$ 也是有理数，故
$$
h((1-t)x+ty)=(1-t)h(x)+t h(y).
$$
给两侧补回常数，恰得到 $g$ 的有理比例公式。例 7.6 的非线性加性函数 $f$ 在所有有理输入上都为零。因此 $g_*(x)=3x+5+f(x)$ 连同样的两个规定值也满足，且满足全部有理比例公式，却不是仿射函数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4　题解。** 取 $x=y=0$ 得 $u(0)=u(0)^2$，所以 $u(0)$ 为 $0$ 或 $1$。若 $u(0)=0$，由 $u(x)=u(x)u(0)$ 得 $u\equiv0$；若 $u(0)=1$，则 $u(x)u(-x)=1$ 对每个 $x$ 成立，所以各值严格为正。题给 $u(2)=9$ 排除了零解，故可令 $f=\log u$。乘法方程变成 $f$ 的加法方程，$u$ 有上界的区间上 $f$ 也有上界（这个上界可取为 $u$ 的任意正上界的对数）。由命题 7.2 得 $f(x)=cx$。所以 $u(x)=e^{cx}$，而 $e^{2c}=9$ 给出 $c=\log3$。最终 $u(x)=3^x$，$u(-3)=1/27$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5　题解。** $h$ 加性，且对任意有理数 $r$，有 $h(r)=f(r)-f(1)r=0$。假设排除了 $h$ 恒零，因此能选 $b$ 使 $h(b)\ne0$。给定任意两个非空开区间 $I,J$，先取有理数 $q$ 使 $q h(b)\in J$（非零实数的有理倍数集稠密）。再取有理数 $r$ 使 $r+qb\in I$，由有理齐次和加法性，
$$
h(r+qb)=q h(b)\in J .
$$
因此 $h$ 的图像与每个开矩形 $I\times J$ 相交，从而稠密。映射 $(x,y)\mapsto(x,y+f(1)x)$ 是平面的自同胚，其逆映射从第二坐标减去 $f(1)x$。它把 $h$ 的图像映为 $f$ 的图像，也把稠密集映为稠密集，所以后者同样在平面稠密。这一步没有再构造新的基。

</div>
