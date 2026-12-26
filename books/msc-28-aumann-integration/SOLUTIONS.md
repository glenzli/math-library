# 习题解答

## 第一章　逐点的最优选择何时可测

<div data-mb-solution="aumann-01-two-point-values-answer" data-mb-for="aumann-01-two-point-values">

**1.1　两个可测候选点。** 对开集 $O$，$F$ 命中 $O$ 的域是 $a^{-1}(O)\cup b^{-1}(O)$，所以命中可测。令 $u(x)=\min\{a(x),b(x)\}$、$v(x)=\max\{a(x),b(x)\}$，两者均可测。若 $p\ge0$，则 $h_F(x,p)=p v(x)$，可取 $s_p=v$。若 $p<0$，则 $h_F(x,p)=p u(x)$，可取 $s_p=u$。$p=0$ 时 $v$ 仍是选择，且支撑读数为零。

</div>

<div data-mb-solution="aumann-01-closed-truncation-answer" data-mb-for="aumann-01-closed-truncation">

**1.2　截到闭半轴上。** 在给定范围内有 $-x\le0<3/2$。因此交集非空恰当 $2-x\ge3/2$，即 $0\le x\le1/2$。这时限制集为 $[3/2,2-x]$。最大化 $-z$ 需取最小的 $z$，故可用恒值选择 $s_{-1}(x)=3/2$，读数恒为 $-3/2$。当 $x=1/2$ 时限制集退化为单点，仍成立。

</div>

<div data-mb-solution="aumann-01-vertical-segments-answer" data-mb-for="aumann-01-vertical-segments">

**1.3　倾斜方向读不同的端点。** 方向 $(2,-1)$ 对 $(x,t)$ 的读数是 $2x-t$，在 $t=-x$ 最大，故支撑读数为 $3x$、极大选择为 $(x,-x)$。方向 $(0,1)$ 的读数是 $t$，在 $t=2-x$ 最大，故支撑读数为 $2-x$、选择为 $(x,2-x)$。范数平方 $x^2+t^2$ 的最大值只需比较两个端点，因为区间内 $|t|\le\max\{x,2-x\}$。$x\le1$ 时 $x\le2-x$，所以 $r_F(x)=\sqrt{x^2+(2-x)^2}$。

</div>

<div data-mb-solution="aumann-01-measurability-obstruction-answer" data-mb-for="aumann-01-measurability-obstruction">

**1.4　逐点有选择还缺什么。** 因为每个容许集是单点，唯一的选择在 $0$ 取 $0$，在其他点取 $1$。开集 $O=(-1/2,1/2)$ 的原像为 $\{0\}$，它不属于给定的 $\sigma$ 代数，故该选择不可测。$F$ 命中 $O$ 的事件恰好也是 $\{0\}$，所以这是一个失败的开集测试。

</div>

<div data-mb-solution="aumann-01-variable-directions-answer" data-mb-for="aumann-01-variable-directions">

**1.5　方向也随观测改变。** 对 $p$ 的各坐标先截到 $[-n,n]$，再向下取至距离 $2^{-n}$ 的网格点，得到可测有限值函数 $p_n$，且 $p_n(x)\to p(x)$。对 $p_n$ 的每个取值 $q$，在可测集 $\{p_n=q\}$ 上有 $h_F(x,p_n(x))=h_F(x,q)$，右边由定理 1.2 可测。有限分片给出 $h_F(\cdot,p_n(\cdot))$ 可测。又

$$
|h_F(x,p_n(x))-h_F(x,p(x))|\le r_F(x)|p_n(x)-p(x)|\longrightarrow0,
$$

因为紧性使得每个 $r_F(x)$ 有限。逐点极限是可测函数。

</div>

## 第二章　积分后所有可能的值组成什么集合

<div data-mb-solution="aumann-02-vertical-integral-answer" data-mb-for="aumann-02-vertical-integral">

**2.1　积分后的竖线段。** 所有选择的第一坐标均为 $x$，故积分的第一坐标总是 $1/2$。第二坐标的积分受

$$
\int_0^1(-x)\,dx=-\tfrac12,\qquad \int_0^1(2-x)\,dx=\tfrac32
$$

约束。对任意 $r\in[-1/2,3/2]$ 取选择 $s_r(x)=(x,-x+(r+1/2))$。因 $0\le r+1/2\le2$，第二坐标在容许区间内，且积分为 $r$。所以积分集为 $\{1/2\}\times[-1/2,3/2]$。方向 $(2,-1)$ 的读数 $1-r$ 的最大值是 $3/2$，也等于第一章的方向读数 $3x$ 在 $[0,1]$ 上的积分。

</div>

<div data-mb-solution="aumann-02-two-atoms-answer" data-mb-for="aumann-02-two-atoms">

**2.2　两原子上有哪些可达值。** 设第一点选 $u$，第二点选 $v$，积分为 $(u+2v)/3$。若 $u=0$，则积分为 $-2/3$ 或 $2/3$。若 $u=2$，则积分为 $0$ 或 $4/3$。因此对 $p\ge0$，支撑函数为 $4p/3$，对 $p<0$ 则为 $-2p/3$。闭凸包是 $[-2/3,4/3]$，例如 $1/3$ 在其中却不在四个可达积分里。

</div>

<div data-mb-solution="aumann-02-intervals-answer" data-mb-for="aumann-02-intervals">

**2.3　可测区间的积分。** 对有理端点开区间 $(u,v)$，$F(x)$ 命中它当且仅当 $a(x)<v$ 且 $b(x)>u$。这给出可测命中事件。任意开集是这类开区间的可数并，所以 $F$ 命中可测。半径由 $|a|+|b|$ 控制，因而可积。任何选择的积分都在 $[\int a,\int b]$ 内。用 $s_\theta=(1-\theta)a+\theta b$（$0\le\theta\le1$）可取到这个闭区间的每一个点。如果两个端点积分相等，同一公式给出唯一的积分值。

</div>

<div data-mb-solution="aumann-02-constant-nonconvex-answer" data-mb-for="aumann-02-constant-nonconvex">

**2.4　三个离散候选变成三角形。** 在 Lebesgue 区间上应用命题 2.4，其中 $E_1=[0,1]$。积分集为三个候选点的凸包，即

$$
\{(u,v):0\le v\le1,\ |u|\le 1-v\}.
$$

实际上若三点的权重依次为 $\alpha,\beta,\gamma$，则 $(u,v)=(\beta-\alpha,\gamma)$，故 $|u|\le\alpha+\beta=1-v$。反过来在上述区域中可取 $\gamma=v$、$\alpha=(1-v-u)/2$、$\beta=(1-v+u)/2$。取 $[0,1/4)$、$[1/4,1/2)$、$[1/2,1]$ 上的选择分别为三个候选值，积分为 $(-1/4+1/4,1/2)=(0,1/2)$。在质量为 $1$ 的单点上，积分就是该点所选的值，所以积分集是原来的三个点，且不能取得 $(0,1/2)$。

</div>

<div data-mb-solution="aumann-02-integrable-not-square-integrable-answer" data-mb-for="aumann-02-integrable-not-square-integrable">

**2.5　可积控制与平方可积。** 半径为 $r_F(x)=x^{-1/2}$。其积分等于 $2$，而 $\int_\varepsilon^1 r_F(x)^2\,dx=-\log\varepsilon\to\infty$（$\varepsilon\downarrow0$）。按第 2.3 题，区间端点的积分给出 $\mathcal I_\lambda(F)=[0,2]$，可取 $s_\theta(x)=\theta x^{-1/2}$ 得到值 $2\theta$。对 $s=s_{1/2}$，有

$$
0\le \frac{s}{1+r_F}=\frac{r_F}{2(1+r_F)}\le\tfrac12.
$$

加权测度 $\eta$ 的总质量是 $\int_0^1(1+r_F)\,d\lambda=3$，所以这个商的 $L^2(\eta)$ 范数平方不超过 $3/4$。

</div>
