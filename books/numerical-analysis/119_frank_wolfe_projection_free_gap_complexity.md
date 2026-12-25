# 第一百一十九章 Frank–Wolfe 无投影凸优化、对偶间隙与稀疏迭代

此前约束优化常以投影或近端步实现，但对某些凸集合，欧氏投影本身代价很高，而线性目标的最小化却非常容易。例如单纯形上的线性目标只需寻找最小分量。Frank–Wolfe 方法以线性极小化代替投影，同时提供可计算的对偶间隙。这里证明函数值收敛率、间隙复杂度以及不精确线性子问题的影响。

## 119.1 线性极小化与可计算证书

设 $C\subset\mathbb R^d$ 非空、紧、凸，直径 $D>0$；若 $D=0$，问题只有唯一可行点，无需迭代。设 $f$ 在包含 $C$ 的开邻域上连续可微且凸，梯度在 $C$ 上具有 Lipschitz 常数 $L>0$。令 $f_*=\min_C f$，极小点存在。记 $\mathcal C=LD^2$，这是一个有效曲率上界，不要求是最小可用曲率常数。

对当前点 $x\in C$、$g=\nabla f(x)$，令

$$
s(x)\in\arg\min_{v\in C} g^Tv,\qquad
\mathcal G(x)=g^T(x-s(x)).
$$

线性极小点由紧性存在，可能不唯一，但间隙 $\mathcal G(x)$ 与选取无关。因为 $x$ 自己可行，$\mathcal G(x)\ge0$。由凸性，对任意极小点 $x_* \in C$，

$$
f(x)-f_*\le g^T(x-x_*)\le g^T(x-s(x))=\mathcal G(x).
$$

故 $f(x)-\mathcal G(x)$ 是一个可计算全局下界，$f(x)$ 是上界。若 $\mathcal G(x)=0$，就得到当前点全局最优的证书；反过来若 $x$ 最优，对任意可行线段从它出发的方向导数非负，故 $s$ 的方向也非负，间隙为零。这不需要无约束最优点条件 $\nabla f(x)=0$，实际约束优化常有非零最优梯度。

Frank–Wolfe 步为

$$
x^+=x+\gamma(s(x)-x),\qquad 0\le\gamma\le1.
$$

由凸性它自动可行。若 $C$ 为有限顶点凸包，可以选择极小线性目标的一个顶点作 $s(x)$，从单顶点起点开始，每次最多增加一个支撑点。因此即使环境维数很大，迭代也可以用少量原子的凸组合表示。

## 119.2 函数值的 $1/t$ 率

由沿可行线段积分得到的光滑下降引理，

$$
f(x+\gamma(s-x))\le f(x)-\gamma\mathcal G(x)+\frac{\mathcal C}{2}\gamma^2 .
$$

记 $h_t=f(x_t)-f_*\ge0$，则 $h_{t+1}\le(1-\gamma_t)h_t+\mathcal C\gamma_t^2/2$。

**定理（经典函数值复杂度）。** 取预先安排的步长 $\gamma_t=2/(t+2)$，从 $t=0$ 开始，则

$$
h_t\le \frac{2\mathcal C}{t+2}\qquad(t\ge1).
$$

若每一步改为在整条 Frank–Wolfe 线段上精确最小化 $f$，同样结论成立。

**证明。** 第一步 $\gamma_0=1$，因此 $h_1\le\mathcal C/2\le2\mathcal C/3$，无需提前知道初始函数差的上界。假如 $h_t\le2\mathcal C/(t+2)$，则

$$
h_{t+1}\le \frac{t}{t+2}\frac{2\mathcal C}{t+2}
+\frac{2\mathcal C}{(t+2)^2}
=\frac{2\mathcal C(t+1)}{(t+2)^2}
\le\frac{2\mathcal C}{t+3}.
$$

最后利用 $(t+1)(t+3)\le(t+2)^2$。归纳得证。线搜索的函数值不大于所安排步长的函数值，故满足同一递推。

该结论控制最后迭代点的函数差，但 $\mathcal G(x_t)$ 本身可能比 $h_t$ 大得多，不能由 $h_t\le\mathcal G(x_t)$ 推出间隙的上界。下面另行控制可计算证书的复杂度。

## 119.3 后半程最小间隙与线搜索

设算法用精确线搜索或其他保证至少达到每条线段上任意比较步长所给模型下降的规则。对整数 $N\ge1$，在第 $N,\ldots,2N-1$ 步的比较步长取 $\gamma=1/N$。由下降引理及线搜索最优性，

$$
h_{t+1}-h_t\le-\frac1N\mathcal G(x_t)+\frac{\mathcal C}{2N^2}.
$$

对这 $N$ 步求和，使用末端函数差非负，有

$$
\min_{N\le t<2N}\mathcal G(x_t)
\le\frac1N\sum_{t=N}^{2N-1}\mathcal G(x_t)
\le h_N+\frac{\mathcal C}{2N}
\le\frac{2\mathcal C}{N+2}+\frac{\mathcal C}{2N}.
$$

因此在至多 $2N$ 次线性极小化之后，可以通过记录这段迭代中的最小间隙找到具有 $O(\mathcal C/N)$ 的全局最优误差证书。也可以选择上界模型的最优短步

$$
\gamma_t=\min(1,\mathcal G(x_t)/\mathcal C),
$$

因为其二次模型值不超过任何 $\gamma\in[0,1]$ 下的模型值，故前两节的比较递推均适用。此短步无需精确的一维线搜索，只需知道一个有效曲率上界。

## 119.4 加性误差的线性子问题

实际线性极小化可能只返回 $\tilde s_t\in C$，满足

$$
g_t^T\tilde s_t\le \min_{v\in C}g_t^Tv+\delta_t,
\qquad\delta_t\ge0.
$$

记 $\tilde{\mathcal G}_t=g_t^T(x_t-\tilde s_t)$。则 $\mathcal G(x_t)-\delta_t\le\tilde{\mathcal G}_t\le\mathcal G(x_t)$，所以经认证的误差上界是 $\tilde{\mathcal G}_t+\delta_t$（而不是仅使用可能低估的 $\tilde{\mathcal G}_t$）。

对任意 $\gamma_t\in[0,1]$，采用对应的近似原子得

$$
h_{t+1}\le(1-\gamma_t)h_t+\gamma_t\delta_t+\frac{\mathcal C}{2}\gamma_t^2.
$$

若 $\gamma_t=2/(t+2)$、$\delta_t\le\mathcal C/(t+2)$，最后两项之和至多 $4\mathcal C/(t+2)^2$。第一步给 $h_1\le\mathcal C$，同一归纳得到

$$
h_t\le\frac{4\mathcal C}{t+2}\qquad(t\ge1).
$$

所以让线性子问题的绝对误差随 $1/t$ 下降，可保持函数误差阶数。若使用固定误差界 $\delta_t\le\bar\delta$，令 $e_t=h_t-\bar\delta$，同一递推给 $e_{t+1}\le(1-\gamma_t)e_t+\mathcal C\gamma_t^2/2$，从而 $h_t\le\bar\delta+2\mathcal C/(t+2)$，存在无法由该证明消除的线性子问题误差底。

若预期得到单调下降但 $\tilde{\mathcal G}_t<0$，不能直接说近似方向一定下降；可以选取模型最小步长 $\gamma=0$ 不移动，也可以重新求更精确的线性极小点。上述误差递推不需要每步严格下降，因此两种步长模式应明确区分。

## 习题

<div data-mb-exercise="ch119-ex01">

证明 Frank–Wolfe 间隙的上下界证书与零间隙充要最优性；给出最优梯度非零的约束例子。

</div>

<div data-mb-exercise="ch119-ex02">

设 $\gamma_t=2/(t+2)$，从第0步计算递推的首项，再严格证明 $h_t\le2\mathcal C/(t+2)$。解释为什么不能直接把这一结论改写为 $\mathcal G(x_t)\le2\mathcal C/(t+2)$。

</div>

<div data-mb-exercise="ch119-ex03">

从线搜索的比较步长 $1/N$ 推导后半程最小间隙界，并给出保证某个间隙不超过 $\epsilon$ 的线性极小化调用次数上界。

</div>

<div data-mb-exercise="ch119-ex04">

对加性线性极小化误差 $\delta_t\le\bar\delta$，证明固定误差底；说明已计算的 $\tilde{\mathcal G}_t$ 如何转成一个保守的最优性证书。

</div>

<div data-mb-exercise="ch119-ex05">

设 $C=\Delta_d$ 为概率单纯形，$f(x)=\|x-v\|^2/2$。写出线性极小化点和精确线搜索步长；若 $x_0$ 为单顶点，说明 $t$ 次迭代后最多有多少个非零坐标。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十九章)
