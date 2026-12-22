# 第九章　把预测值换成损失，复杂度增加多少

一个学习规则输出的是分数，实际评估时往往要先把这个分数变成有单位的损失。譬如将连续的预测值改成稳健误差，几个分数本来很接近，经过变换后会不会突然变得难以同时估计？若变换在每个观测位置的斜率都有上界，就可以逐个位置回答，不必替全体损失重新计数。本章把这种传递关系证明出来，再用于一条含训练与总体风险的误差界。绝对值、常数平移和参考损失的区别，在这里都不能靠记忆省略。

## 9.1 逐个位置换成 Lipschitz 函数

设 $T\subset\mathbb R^n$ 为非空有限集，$\varepsilon_i$ 是独立的等概率正负号。区分两种条件复杂度：
$$
r(T)=\mathbb E_\varepsilon\sup_{t\in T}\frac1n\sum_i\varepsilon_i t_i,\qquad
r_{\pm}(T)=\mathbb E_\varepsilon\sup_{t\in T}\left|\frac1n\sum_i\varepsilon_i t_i\right|.
$$
对一个固定样本，$T$ 可以是所有候选函数在这一样本上的预测向量集。以下期望只对额外抽取的符号取。

**定理 9.1（Rademacher 收缩）。** 若 $\phi_i:\mathbb R\to\mathbb R$ 的共同 Lipschitz 上界为 $L\ge0$，令 $\Phi(t)=(\phi_1(t_1),\ldots,\phi_n(t_n))$。则
$$
r(\Phi(T))\le Lr(T).
$$
若还满足 $\phi_i(0)=0$ 对所有 $i$ 成立，则
$$
r_{\pm}(\Phi(T))\le 2Lr_{\pm}(T).
$$

**证明。** 先证明不取绝对值的版本。不妨先去掉总因子 $1/n$，固定除第 $i$ 个以外的符号，其余项写成任意函数 $g(t)$。对第 $i$ 个符号求平均得到
$$
\begin{aligned}
&\tfrac12\sup_s[g(s)+\phi_i(s_i)]+\tfrac12\sup_t[g(t)-\phi_i(t_i)]\\
&\quad=\tfrac12\sup_{s,t}[g(s)+g(t)+\phi_i(s_i)-\phi_i(t_i)]\\
&\quad\le\tfrac12\sup_{s,t}[g(s)+g(t)+L|s_i-t_i|]\\
&\quad=\tfrac12\sup_s[g(s)+Ls_i]+\tfrac12\sup_t[g(t)-Lt_i].
\end{aligned}
$$
最后等号利用同时允许 $(s,t)$ 和 $(t,s)$，故绝对值可以换成带正负的差，再拆回两个上确界。逐坐标重复并恢复 $1/n$，得到 $Lr(T)$。

若求绝对值，把零向量加入 $T$。因为 $\Phi(0)=0$，变换后的正向、负向上确界都非负，从而两者最大值不超过其和。符号的对称性给 $r_{\pm}(\Phi(T))\le2r(\Phi(T\cup\{0\}))$。第一部分控制右端，且 $r(T\cup\{0\})\le r_{\pm}(T)$，故得结论。 $\square$

第一条不要求 $\phi_i(0)=0$。固定的加法项进入未取绝对值的符号和后，期望正好为零；一旦套上绝对值，这个抵消就不成立了。更广泛的损失与风险复杂度关系见 [Bartlett 与 Mendelson 的研究](https://jmlr.org/papers/v3/bartlett02a.html)。

## 9.2 用收缩界控制相对损失

设 $Z_i=(X_i,Y_i)$ 独立同分布，$\mathcal F$ 为有限评分函数类。损失 $0\le\ell(u,y)\le B$，且第一变量具有统一 Lipschitz 常数 $L$。定义参考损失后的类
$$
h_f(x,y)=\ell(f(x),y)-\ell(0,y),\qquad
T(X)=\{(f(X_1),\ldots,f(X_n)):f\in\mathcal F\}.
$$

**推论 9.2（相对风险的一致偏差）。** 对任意 $0<\delta<1$，以至少 $1-\delta$ 的概率有
$$
\sup_{f\in\mathcal F}|(P_n-P)h_f|
\le 4L\,\mathbb E_X r_\pm(T(X))
   + B\sqrt{\frac{2\log(1/\delta)}{n}}.
$$
若 $\widehat f$ 最小化经验损失 $P_n\ell(f(X),Y)$，其总体风险与最优总体风险的差不超过右侧的两倍。

**证明。** [第七章](07_symmetrization_and_bounded_differences.md)的对称化论证对有界实值类同样成立：用独立副样本换掉未知总体期望，再对每对交换输入，得到均匀偏差期望不超过损失类的绝对符号复杂度的两倍。固定 $Z_1,\ldots,Z_n$ 后，$\phi_i(u)=\ell(u,Y_i)-\ell(0,Y_i)$ 满足 $\phi_i(0)=0$，故定理 9.1 再给因子 $2L$。另一方面，$h_f\in[-B,B]$，改变一个样本最多改变上确界 $2B/n$；有界差分给第二项。

最后，减去参考损失不改变任何两个函数的经验损失差或总体损失差。若 $f_*$ 为有限类上的总体最优者，
$$
Ph_{\widehat f}-Ph_{f_*}
=(P-P_n)h_{\widehat f}+(P_nh_{\widehat f}-P_nh_{f_*})+(P_n-P)h_{f_*}
\le 2\sup_f |(P_n-P)h_f|.
$$
这就得到风险结论。 $\square$

## 9.3 线性评分类不需要先数候选参数

对 $f_w(x)=w^\top x$，$\|w\|_2\le W$，在固定特征样本上有对称的向量集 $T(X)$，而
$$
r_\pm(T(X))
=\frac Wn\mathbb E_\varepsilon\left\|\sum_i \varepsilon_i X_i\right\|_2
\le \frac Wn\left(\sum_i\|X_i\|_2^2\right)^{1/2}.
$$
第一个式子由欧氏对偶范数给出；第二步用 Cauchy–Schwarz，展开二阶矩后不同符号的交叉项为零。若特征范数至多 $R$，复杂度不超过 $WR/\sqrt n$。任意这一球内的有限候选类也受同样的界。在有限维的整个闭球上，若损失 Lipschitz、特征有界，上确界可用可数稠密参数逼近，有限类结果同样可通过递增近似传递。这与给参数维数单独付费的粗糙计数界不同，依赖的是同一套范数与特征尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 取 $T=\{(-1,0),(1,1)\}$，两个坐标都用 $\phi_i(u)=|u|$。逐个枚举符号，算 $r(T)$ 和 $r(\Phi(T))$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 用 $n=1$ 的集合与函数构造反例，说明 $\phi(0)\ne0$ 时绝对符号复杂度不能用定理 9.1 的第二条去界；同时检查第一条仍可用。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在线性评分例中令 $n=2$，$X_1=(1,0)^\top$、$X_2=(0,2)^\top$、$W=3$，算条件复杂度的精确值。为什么这里 Cauchy–Schwarz 的上界恰好取到？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 若 $T$ 关于原点对称，每个 $\phi_i$ 都是奇函数且满足定理假设，证明 $r_\pm(\Phi(T))\le Lr_\pm(T)$，即不需要因子 $2$。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若 $B=L=1$、$WR\le1$、$n=400$、$\delta=0.05$，用推论 9.2 求一个经验最优者的总体超额风险上界。这里的参考损失用不用单独估计？

</div>
