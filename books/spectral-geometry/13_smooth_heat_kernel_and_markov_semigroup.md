# 第十三章　闭流形上的光滑热核与 Markov 半群

上一章已构造平方可积热核；它足以算热迹，却不能告诉我们某个指定点的对角读数。现在要把核从几乎处处定义的等价类变成一个确定的光滑函数。关键是比较两种速度：本征函数的各阶导数对本征值最多呈多项式增长，而正时间的热乘子按指数衰减。得到逐点核之后，还要单独证明它非负；这一性质不从各项系数皆正自动推出。

## 13.1 本征函数导数估计与热核光滑性

设 $(M,g)$ 是闭的 $d$ 维光滑黎曼流形，$d\ge1$，不先要求连通。沿用第十一章的非负算子 $A=-\Delta_g$，其中 $\Delta_g=\operatorname{div}_g\nabla$。取实正交本征基 $(e_j)$，$Ae_j=\lambda_j e_j$。本节使用标准椭圆正则性与 Sobolev 嵌入，准确地说：对每个整数 $s\ge0$，若 $Av$ 在 $H^s$ 且 $v\in L^2$（方程按分布理解），则 $v\in H^{s+2}$，并有估计
$$
\|v\|_{H^{s+2}}\le C_s\bigl(\|Av\|_{H^s}+\|v\|_2\bigr).
\tag{13.1}
$$
这是固定紧流形上椭圆二阶算子的估计，可见 [Canzani，*Analysis on Manifolds via the Laplacian*](https://canzani.web.unc.edu/wp-content/uploads/sites/12623/2016/08/Laplacian.pdf) 的椭圆估计与热方程各节。Sobolev 嵌入将 $H^m$ 嵌入 $C^k$，只要 $m>k+d/2$。

**引理 13.1（本征函数的多项式导数界）。** 每个 $e_j$ 都光滑，且给任意整数 $k\ge0$，有常数 $C_k$ 和整数 $r_k$（与 $j$ 无关），使
$$
\|e_j\|_{C^k}\le C_k(1+\lambda_j)^{r_k}.
\tag{13.2}
$$

**证明。** 先用 $\|e_j\|_2=1$ 和式 (13.1)，得 $\|e_j\|_{H^2}\le C(1+\lambda_j)$。若已读出 $H^{2r}$ 的上界 $C_r(1+\lambda_j)^r$，则把 $Ae_j=\lambda_j e_j$ 代回 (13.1)，得到 $H^{2r+2}$ 上界为某常数乘 $(1+\lambda_j)^{r+1}$。如此归纳，再取 $2r_k>k+d/2$ 用嵌入。因为 $k$ 任意，弱本征函数有唯一的光滑代表；以下都用这个代表。

**定理 13.2（光滑谱热核）。** 对 $t>0$，
$$
k(t,x,y)=\sum_j e^{-t\lambda_j}e_j(x)e_j(y)
\tag{13.3}
$$
在 $(0,\infty)\times M\times M$ 上光滑，在每个 $t\ge\delta>0$ 的时间带内，级数及任意固定阶的时空导数一致收敛。它是第十二章积分核类的唯一连续代表，并满足
$$
\begin{aligned}
\partial_t k&=\Delta_x k=\Delta_y k,\qquad k(t,x,y)=k(t,y,x),\\
k(t+s,x,y)&=\int_M k(t,x,z)k(s,z,y)\,\mathrm dV_g(z),\\
Z_g(t)&=\int_M k(t,x,x)\,\mathrm dV_g(x).
\end{aligned}
\tag{13.4}
$$

**证明。** 在时空中求任何固定阶导数，每一项的绝对值由 (13.2) 控制为 $C e^{-\delta\lambda_j}(1+\lambda_j)^N$。因为 $(1+\lambda)^N e^{-\delta\lambda/2}$ 在 $\lambda\ge0$ 有界，级数主项可由常数乘热迹 $Z_g(\delta/2)$ 控制，第十二章已证有限。故所有局部坐标导数都一致收敛，可逐项微分；取本征方程即得热方程，换两变量即得对称。它的 $L^2$ 类与第十二章的级数极限相同，连续函数若几乎处处相等就处处相等，故代表唯一。半群恒等可先作双有限求和并应用 $\int_M e_i e_j=\delta_{ij}$，再用一致收敛传极限，左右均从正时间定义。直接在 (13.3) 取对角并积分，因一致收敛及 $\int_Me_j^2=1$，得到最后一式。这里逐点对角读数成立，是新证明了存在连续代表，不是给原 $L^2$ 等价类随意指定了对角值。

## 13.2 保持质量、正性与初值

**命题 13.3（平滑初值的经典热流）。** 对 $f\in C^\infty(M)$，$u(t)=H_tf$ 在 $t>0$ 满足 $\partial_tu=\Delta_g u$，且 $H_tf\to f$ 于任意固定 $C^k$ 范数，当 $t\downarrow0$。若 $f$ 实值，则所有 $t\ge0$ 有
$$
\min_M f\le H_tf(x)\le\max_M f .
\tag{13.5}
$$

**证明。** 记 $a_j=\langle f,e_j\rangle$。对任一整数 $b\ge0$，自伴性和分部积分给
$$
(1+\lambda_j)^b a_j=\langle (1+A)^b f,e_j\rangle,
\qquad
|a_j|\le\|(1+A)^b f\|_2(1+\lambda_j)^{-b}.
$$
由第十二章的计数上界，$\sum_j(1+\lambda_j)^{-q}<\infty$ 对 $q>d/2$：将 $1+\lambda_j$ 按 $[2^\ell,2^{\ell+1})$ 分组，每组最多 $C2^{(\ell+1)d/2}$ 项。固定 $k$ 后，选 $b>r_k+d/2$，便知 $\sum_j e^{-t\lambda_j}a_j e_j$ 在 $t\ge0$ 一致收敛于 $C^k$。在 $t=0$ 其 $L^2$ 极限为 $f$，故平滑函数读数就是 $f$；同样的可和主项控制 $t\downarrow0$ 的差。正时间的热方程由定理 13.2 直接得到。

对上界，在任一紧时间区间 $[0,T]$ 中看 $v=u-\varepsilon t$。若有值超过初始最大值，则 $v$ 的时空最大在正时间取得。空间拉普拉斯在那里非正，时间导数非负（若在 $T$ 处，从左读）。两者矛盾于 $(\partial_t-\Delta)v=-\varepsilon$。令 $\varepsilon\downarrow0$ 得上界，对 $-u$ 同理得下界。这一步只用紧性和光滑热方程，没有假定积分核已非负。

**推论 13.4（热核是保质量的正核）。** 正时间有
$$
k(t,x,y)\ge0,\qquad \int_M k(t,x,y)\,\mathrm dV_g(y)=1.
\tag{13.6}
$$
在连续函数空间上，$H_t$ 保持常数、保正且是最大范数压缩；当 $t\downarrow0$ 时，它对每个连续初值一致收敛到该初值。

**证明。** 因 $A1=0$，谱定义给 $H_t1=1$，核表示即给积分。不妨设在某个 $(t_0,x_0,y_0)$ 核为负，用连续性取一块邻域，并在其中选一个非零的非负光滑测试函数。把它当初值，时刻 $t_0$ 的 $x_0$ 温度严格为负，却与 (13.5) 冲突。因此核逐点非负。随后积分立即给压缩和保正。对连续 $f$，选一致逼近的光滑 $f_\varepsilon$，运用压缩把 $H_t f-H_t f_\varepsilon$ 的最大范数控制为 $\varepsilon$，再用命题 13.3 让 $H_t f_\varepsilon-f_\varepsilon$ 一致趋零。原差由三角不等式收敛到零。

非负与严格正不同：非连通空间中，热量不会穿过两个不相交的分支。下一章讨论当空间连通且 Ricci 曲率非负时怎样从一点的温度定量控制另一点。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对整数 $r\ge1$，用谱展开写出 $\|(1+A)^rH_t\|_{2\to2}$ 的精确谱表达，并将谱参数放宽到 $\lambda\ge0$ 得到一个显式的 $t$ 上界。提示：找 $(1+\lambda)^r e^{-t\lambda}$ 的最大点。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 若 $\Phi$ 是 $M$ 的等距微分同胚，证明 $k(t,\Phi x,\Phi y)=k(t,x,y)$。若等距群可把任一点送到任一点，求 $k(t,x,x)$，并与平直环面的例子对照。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 对光滑 $f$，证明 $t\downarrow0$ 时 $(H_t f-f)/t\to\Delta_g f$，并说明收敛在任意固定 $C^k$ 中成立。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 若 $M$ 有分支 $M_1,\ldots,M_c$，证明不同分支之间 $k(t,x,y)=0$。再求同一分支上的长时极限，并用最小正本征值给出一致指数衰减界（可取 $t\ge1$）。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 对实连续 $f$，证明 $(H_tf)^2\le H_t(f^2)$。若 $M$ 连通，令 $\bar f$ 为体积平均值，证明 $\|H_tf-\bar f\|_2^2\le e^{-2t\lambda_1}\|f-\bar f\|_2^2$，指出什么时候可以取得等号。

</div>
