# 习题解答

## 第一章

<div data-mb-solution="solve-rankselect-ch01-ex01" data-mb-for="rankselect-ch01-ex01">

**习题 1.1 解。** 两个标准误分别是 $2/\sqrt4=1$、$3/\sqrt9=1$。真实最优样本均值减去另一个均值的方差为 $1+1=2$。若均值间隔是 $\sqrt2$，其差服从 $N(\sqrt2,2)$，正确选择概率为 $\Phi(\sqrt2/\sqrt2)=\Phi(1)$。

一般的正间隔 $\Delta$ 给 $\Phi(\Delta/\sqrt2)$。因为 $\Phi$ 严格递增，达到 $\Phi(3/2)$ 等价于 $\Delta/\sqrt2\ge3/2$，所以最小间隔是 $3\sqrt2/2$。

</div>

<div data-mb-solution="solve-rankselect-ch01-ex02" data-mb-for="rankselect-ch01-ex02">

**习题 1.2 解。** 三个均值的方差为 $4,1,9$，不同均值的协方差为零。两个比较的方差依次为 $5,13$，非对角协方差只留下共有的 $\operatorname{Var}(Y_b)=4$。所求矩阵和相关系数为

$$
\begin{pmatrix}5&4\\4&13\end{pmatrix},\qquad
\frac4{\sqrt{65}}.
$$

给定共用的标准正态变量 $Z_b$，两次比较独立且各自的条件胜率都是 $Z_b$ 的严格递增函数。对有连续分布的 $Z_b$，第 1.3 节的协方差公式给出严格正的协方差。因此同时胜过两个对手的概率严格大于各自无条件胜率之积。

</div>

<div data-mb-solution="solve-rankselect-ch01-ex03" data-mb-for="rankselect-ch01-ex03">

**习题 1.3 解。** 给定第一组的标准化读数 $Z=z$，两组对手均低于其读数的概率为 $\Phi(az)^2$。由 $\Phi(-az)=1-\Phi(az)$ 及 $Z$ 的对称性，$\mathbb E\Phi(aZ)=1/2$，所求概率可以写成

$$
\mathbb E\Phi(aZ)^2
=\frac14+\mathbb E\bigl(\Phi(aZ)-\tfrac12\bigr)^2.
$$

当 $z\ne0$，随着 $a$ 增加，$|\Phi(az)-1/2|$ 严格增大。又 $\mathbb P(Z\ne0)=1$，所以期望严格增大。取 $a=1$ 时，三条连续读数完全可交换，指定一条最大概率为 $1/3$。随 $a\downarrow0$，平方项逐点趋于 $0$。随 $a\to\infty$，平方项对 $z\ne0$ 趋于 $1/4$。由控制收敛，所求极限依次是 $1/4$ 与 $1/2$。

</div>

<div data-mb-solution="solve-rankselect-ch01-ex04" data-mb-for="rankselect-ch01-ex04">

**习题 1.4 解。** 至少输给一个对手的概率，由并集上界至多为 $(1-0.9)+(1-0.8)=0.3$。因此正确选择概率至少为 $0.7$。用共享最优样本均值的条件胜率递增性，第 1.3 节给出更高的下界 $0.9\cdot0.8=0.72$。两次都胜出还要求胜过胜率为 $0.8$ 的对手，故上界为 $0.8$。于是 $[0.72,0.8]$ 是用题给胜率得到的区间，乘积下界比并集下界提高 $0.02$。

</div>

<div data-mb-solution="solve-rankselect-ch01-ex05" data-mb-for="rankselect-ch01-ex05">

**习题 1.5 解。** 对每一组 $i,j$，变换后的差为 $Y'_i-Y'_j=\beta(Y_i-Y_j)$。因 $\beta>0$，差的符号与并列的情形都保持，故整套样本排序及最大的下标逐点相同。

在题给例子中，真实的差仍有均值 $1$、方差 $2$，所以正确选择概率为 $\Phi(1/\sqrt2)$。每个新读数的边际方差都是 $1+3=4$，但共同漂移带来协方差 $3$，差的真实方差确实是 $4+4-2\cdot3=2$。若误设它们独立，差的方差会被算成 $8$，得到较低的 $\Phi(1/\sqrt8)$。

</div>

## 第二章

<div data-mb-solution="solve-rankselect-ch02-ex01" data-mb-for="rankselect-ch02-ex01">

**习题 2.1 解。** 最不利均值间隔为 $\delta=1$，每组 $n$ 次时，最优与次优样本均值之差的标准误为 $2\sqrt{2/n}$。因此最不利正确选择概率为 $\Phi(\sqrt n/(2\sqrt2))$。由 $\Phi$ 的严格单调性，

$$
\Phi\!\left(\frac{\sqrt n}{2\sqrt2}\right)\ge\Phi(5/4)
\quad\Longleftrightarrow\quad
n\ge 8(5/4)^2=\frac{25}{2}.
$$

所以最小整数是 $13$，$12<25/2$ 因而未达目标。

</div>

<div data-mb-solution="solve-rankselect-ch02-ex02" data-mb-for="rankselect-ch02-ex02">

**习题 2.2 解。** 因 $du=\varphi(z)\,dz$，有

$$
G_k(a)=\int_0^1 f(u)\,du,\qquad
f(u)=\Phi(\Phi^{-1}(u)+a)^{k-1}.
$$

$f$ 在 $0<u<1$ 递增，端点按极限定义为 $f(0)=0,f(1)=1$。左端和不大于积分，右端和不小于积分。两者相减后各内部项消去，得到 $(f(1)-f(0))/M=1/M$。

当 $k=3,a=0$ 时 $f(u)=u^2$。$M=4$ 的左端和是 $(0+1/16+1/4+9/16)/4=7/32$，右端和为 $15/32$，积分精确值为 $\int_0^1u^2\,du=1/3$。

</div>

<div data-mb-solution="solve-rankselect-ch02-ex03" data-mb-for="rankselect-ch02-ex03">

**习题 2.3 解。** 在最不利构型下，击败任一对手的边际概率都是 $q(n)=\Phi(\delta\sqrt n/(\sqrt2\sigma))$。四次比较中任何一次失败的概率，由并集上界至多为 $4(1-q(n))$。故只要 $q(n)\ge 1-(1-0.95)/4=79/80$，所需的保证就成立。反解得到一个充分样本量

$$
n_{\mathrm{union}}=\left\lceil 2\frac{\sigma^2}{\delta^2}
                   \bigl[\Phi^{-1}(79/80)\bigr]^2\right\rceil.
$$

乘积下界给正确选择概率至少为 $q(n)^4$，所以另一个充分样本量是

$$
n_{\mathrm{prod}}=\left\lceil 2\frac{\sigma^2}{\delta^2}
                     \bigl[\Phi^{-1}((19/20)^{1/4})\bigr]^2\right\rceil.
$$

由 $(1-x)^4>1-4x$ 对 $0<x<1$ 成立，有 $(79/80)^4>19/20$，因此 $(19/20)^{1/4}<79/80$，且两者均在 $1/2$ 以上。故乘积法的连续门槛严格较小，整数样本量 $n_{\mathrm{prod}}\le n_{\mathrm{union}}$，取整后可能相等。

</div>

<div data-mb-solution="solve-rankselect-ch02-ex04" data-mb-for="rankselect-ch02-ex04">

**习题 2.4 解。** 第 $n$ 个设计上最不利正确选择概率恰为 $G_k(\delta_n\sqrt n/\sigma)$。若 $c$ 有限，由连续性极限为 $G_k(c/\sigma)$。若 $c=\infty$，由 $G_k(a)$ 在 $a\to\infty$ 时趋向 $1$，得到极限 $1$。

特别地，$c=0$ 时极限就是 $1/k$，任何更高的固定目标总会在充分晚的设计里失败。$0<c<\infty$ 时，极限严格介于 $1/k$ 与 $1$，低于这个极限的目标最终可保证，高于它的最终达不到。等于极限的目标还须检查有限 $n$ 的实际间隔。

</div>

<div data-mb-solution="solve-rankselect-ch02-ex05" data-mb-for="rankselect-ch02-ex05">

**习题 2.5 解。** 在任意固定正的均值间隔下，正确选择概率随差的方差

$$
v(n_1,n_2)=\frac{\sigma_1^2}{n_1}+\frac{\sigma_2^2}{n_2}
$$

严格下降。因此固定总数 $N$ 时，最优分配等于使 $v$ 最小的分配。对正实数 $n_1,n_2$ 用 Cauchy–Schwarz，

$$
(\sigma_1+\sigma_2)^2
=\left(\frac{\sigma_1}{\sqrt{n_1}}\sqrt{n_1}
       +\frac{\sigma_2}{\sqrt{n_2}}\sqrt{n_2}\right)^2
\le (n_1+n_2)\left(\frac{\sigma_1^2}{n_1}+\frac{\sigma_2^2}{n_2}\right).
$$

等号恰在 $n_1:n_2=\sigma_1:\sigma_2$ 时成立。题给 $N=12$、比例 $1:2$，得到 $(n_1,n_2)=(4,8)$，两项均为容许整数，所以同时是整数问题的唯一最优分配。此时均值差的标准误为 $\sqrt{1/4+4/8}=\sqrt3/2$。等分时标准误为 $\sqrt{1/6+4/6}=\sqrt{5/6}$，大于 $\sqrt3/2$。

</div>
