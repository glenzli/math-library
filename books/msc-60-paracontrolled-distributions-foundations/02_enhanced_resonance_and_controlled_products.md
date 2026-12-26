# 第二章　带增强数据的受控乘积

假设一条参考波 $\theta$ 与分布 $\xi$ 的共振极限已经单独测定。若把 $\theta$ 的振幅改为随位置缓慢变化的 $a(x)$，新的共振可以先取原共振乘上 $a$，再检查两种计算顺序之间的差。一个有限频带的 $a$ 只会轻微移动高频。移动前后的共振权重之差，比权重本身多衰减一阶。这一阶正好能使若干本来不可求和的贡献收敛。

## 2.1　有限频带的系数怎样改变共振

沿用[第一章](01_frequency_pairs_and_resonance.md)的 $\mathbb T$、$B_j$、$\mathcal A^\gamma$、$\prec$ 和 $\circ$。固定整数 $K\ge0$ 和三角多项式 $a=\sum_{|p|\le K}a_p e_p$。记 $M_a=\sum_{|p|\le K}|a_p|$。乘以 $a$ 对任意分布 $f$ 都有定义，Fourier 系数为 $(af)_m=\sum_{|p|\le K}a_p f_{m-p}$。由

$$
(1+K)^{-1}\langle k\rangle\le\langle k+p\rangle\le (1+K)\langle k\rangle
\qquad(|p|\le K),
$$

平移前后的频带编号最多相差只依赖 $K$ 的一个整数。对每个固定 $p$，按输出带内可能的有限个输入带求和，再对 $p$ 求和，可得

$$
\|af\|_\gamma\le C_{\gamma,K}M_a\|f\|_\gamma
\qquad(f\in\mathcal A^\gamma).
$$

此外 $D_a(\theta)=a\prec\theta-a\theta$ 是一个三角多项式。当 $\langle k\rangle\ge4(1+K)$ 时，对每个 $|p|\le K$ 都有 $\chi(\langle p\rangle/\langle k\rangle)=1$，这部分 $\theta_k$ 在差中消去。故 $D_a(\theta)$ 的频率满足 $\langle m\rangle<5(1+K)$。它与任意 $\xi\in\mathcal A^\beta$ 的共振 $D_a(\theta)\circ\xi$ 也只有有限个输入频率对，因为共振要求两个输入频率权重相差不到四倍。对任意固定 $\gamma$，其 $\mathcal A^\gamma$ 范数因此由 $C_{\alpha,\beta,\gamma,K}M_a\|\theta\|_\alpha\|\xi\|_\beta$ 控制，其中 $\theta\in\mathcal A^\alpha$。

对三角多项式 $\theta,\xi$，定义交换子

$$
C_a(\theta,\xi)=(a\theta)\circ\xi-a(\theta\circ\xi).
$$

展开系数后，当某个频率 $p$ 来自 $a$、$k$ 来自 $\theta$、$\ell$ 来自 $\xi$ 时，两项都输出到 $p+k+\ell$，唯一区别是共振权重取在 $(k+p,\ell)$ 还是 $(k,\ell)$ 上。

**命题 2.1（固定频带交换子）。** 设 $\alpha,\beta\in\mathbb R$ 且 $s=\alpha+\beta>-1$。对任意 $\theta\in\mathcal A^\alpha$、$\xi\in\mathcal A^\beta$，公式

$$
C_a(\theta,\xi)=
\sum_{|p|\le K}\sum_{k,\ell}a_p\theta_k\xi_\ell
\bigl(r(k+p,\ell)-r(k,\ell)\bigr)e_{p+k+\ell}
$$

按绝对收敛的 Fourier 级数有定义，并且

$$
\|C_a(\theta,\xi)\|_{s+1}\le C_{\alpha,\beta,K}M_a\|\theta\|_\alpha\|\xi\|_\beta .
$$

**证明。** 多项式情形的公式来自上述展开。一般情形中，只看括号非零的频率对。若 $\langle\ell\rangle<8(1+K)$，则 $r(k+p,\ell)$ 或 $r(k,\ell)$ 非零，迫使 $\langle k\rangle$ 有一个仅依赖 $K$ 的上界。这些低频项形成有限和，在任意固定的 $\mathcal A^\gamma$ 范数中都可用输入范数控制。

若 $\langle\ell\rangle\ge8(1+K)$，其中一个共振权重非零就给出 $\langle k\rangle$ 或 $\langle k+p\rangle$ 在 $\langle\ell\rangle/4$ 与 $4\langle\ell\rangle$ 之间。由于两者相差至多 $K\le\langle\ell\rangle/8$，它们都在 $\langle\ell\rangle/8$ 与 $5\langle\ell\rangle$ 之间。$\chi$ 的 Lipschitz 常数为 $4$，所以两个正向比值对应的 $\chi$ 差至多 $4|p|/\langle\ell\rangle$，反向比值对应的差至多

$$
4\,\frac{\langle\ell\rangle\,|\langle k+p\rangle-\langle k\rangle|}
{\langle k+p\rangle\langle k\rangle}
\le256\,\frac{|p|}{\langle\ell\rangle}.
$$

这使共振差的绝对值有上界 $260|p|/\langle\ell\rangle$。若 $\ell\in B_j$，可用的 $k$ 落在距它有限个编号以内的频带。该整带的 Fourier 系数绝对和因而至多

$$
C_{\alpha,\beta,K}M_a\|\theta\|_\alpha\|\xi\|_\beta\,2^{-(s+1)j}.
$$

因为 $s+1>0$，这些界在 $j$ 上可和。输出权重满足 $\langle p+k+\ell\rangle\le6\langle\ell\rangle$，所以若输出在 $B_i$，只需对 $j\ge\max(0,i-4)$ 求和。求尾和给出同样的常数乘 $2^{-(s+1)i}$。加上先前控制的有限低频，便得到所需范数界。

这个证明直接定义了交换子的差。即使两个形式表达式 $(a\theta)\circ\xi$ 和 $a(\theta\circ\xi)$ 分别不能由第一章的规则定义，差的系数仍因同一个频率对上的相消而可求和。

## 2.2　把参考共振作为附加数据

选 $\alpha\in(2/3,1)$，令 $\beta=\alpha-2$、$s=2\alpha-2$。给定

$$
\theta\in\mathcal A^\alpha,\qquad
\xi\in\mathcal A^\beta,\qquad
Z\in\mathcal A^s.
$$

$Z$ 作为指定的增强共振输入。在所有数据光滑的情形，可以取 $Z=\theta\circ\xi$。更一般地，$s<0$，$Z$ 可以来自某个逼近过程中对该共振的独立控制。现在用第一章的低高项构造一个由 $\theta$ 副受控的表达

$$
u=a\prec\theta+w,\qquad w\in\mathcal A^{2\alpha},
$$

其中 $a$ 仍为固定有限频带的三角多项式。这里指定了控制系数 $a$ 与余项 $w$。因为 $a$ 具有任何正指数的有限范数，命题 1.1 给出 $a\prec\theta\in\mathcal A^\alpha$。故 $u\in\mathcal A^\alpha$，而 $w$ 具有额外正则性。

**定理 2.2（有限频带控制的增强乘积）。** 在上述条件下，以下公式定义 $\mathcal A^\beta$ 中的分布：

$$
u\diamond\xi
=u\prec\xi+\xi\prec u
+aZ+C_a(\theta,\xi)+D_a(\theta)\circ\xi+w\circ\xi.
$$

对固定 $a$，它对 $(\theta,\xi,Z,w)$ 依所列范数连续。若 $\theta,\xi,w$ 是三角多项式并取 $Z=\theta\circ\xi$，所得恰为普通乘积 $u\xi$。

**证明。** 两个非共振项应用命题 1.1。$u\prec\xi$ 属于 $\mathcal A^\beta$，$\xi\prec u$ 属于 $\mathcal A^s$。有限频带乘法给出 $aZ\in\mathcal A^s$，命题 2.1 给出 $C_a(\theta,\xi)\in\mathcal A^{s+1}$，而 $D_a(\theta)\circ\xi$ 是前面证明过的有限频率项。最后，余项正则和为 $2\alpha+\beta=3\alpha-2>0$，所以 $w\circ\xi\in\mathcal A^{3\alpha-2}$。这些空间都连续嵌入 $\mathcal A^\beta$。每项的估计是有界的线性或双线性估计，故在任一项中把两个输入分别作差，得所陈述的连续性。

对三角多项式，可把 $u$ 写成 $a\theta+D_a(\theta)+w$。此时

$$
u\circ\xi
=a(\theta\circ\xi)+C_a(\theta,\xi)
+D_a(\theta)\circ\xi+w\circ\xi.
$$

代入第一章的 Bony 型分解，当 $Z=\theta\circ\xi$ 时即还原普通乘积。因而，只要光滑逼近在所列范数中连同共振一起到达指定的数据，普通乘积就收敛到公式给出的增强乘积。

公式中只把一个未能由范数连续确定的共振项作为附加数据。其他与有限频带系数的误差都有定义。把 $Z$ 改成 $Z+H$，所得乘积改变 $aH$。在本章的构造中，控制表达也随数据给定，不能只用极限分布 $u$ 的点值或 Fourier 系数替代这项选择。

## 2.3　看得见的不同极限

取 $\alpha=3/4$，所以 $\beta=-5/4$、$s=-1/2$。取

$$
a(x)=\cos x,\quad \theta(x)=\xi(x)=\cos(8x),\quad w=0.
$$

因为 $\langle1\rangle/\langle8\rangle=2/9<1/4$，有 $a\prec\theta=a\theta$。直接截断这几个 Fourier 模式，在截断足够大时不会改变任何输入，因而得到普通的 $a\cos^2(8x)$。

现在固定一个实数 $\lambda$，取整数 $N\ge64$，令

$$
\theta_N=\theta+N^{-1}\cos(Nx),\qquad
\xi_N=\xi+2\lambda N\cos(Nx).
$$

高频扰动在各自的 $\mathcal A^{3/4}$ 和 $\mathcal A^{-5/4}$ 范数中都以 $O(N^{-1/4})$ 趋零。因为 $\langle N\rangle/\langle8\rangle>4$，没有跨越这两处频率的共振，故

$$
Z_N=\theta_N\circ\xi_N=\cos^2(8x)+\lambda+\lambda\cos(2Nx)
\longrightarrow \cos^2(8x)+\lambda
\quad\text{于 }\mathcal A^{-1/2}.
$$

同时 $u_N=a\prec\theta_N=a\theta_N$，故普通乘积 $u_N\xi_N$ 的极限由定理 2.2 给出，为

$$
a\cos^2(8x)+\lambda a .
$$

可以直接验算。乘开后的交叉项为 $a(2\lambda N+N^{-1})\cos(8x)\cos(Nx)$，只含离 $N$ 偏移至多 $9$ 的高频，$\mathcal A^{-5/4}$ 范数为 $O(N^{-1/4})$。另一个高频项 $\lambda a\cos(2Nx)$ 也趋零。最后 $\cos x$ 的三角级数振幅由 $1/2$ 变为 $1/2+\lambda$，因为 $\cos x\cos^2(8x)=\tfrac12\cos x+\tfrac14(\cos(17x)+\cos(15x))$。

相同的参考输入 $\theta,\xi$ 可以由不同的高频相关性逼近。两种方式在输入的正则范数中都有同一极限，但增强共振明确记录了会沿乘积保留下来的低频差。对不再限于有限频带的控制系数，上面的移频估计不能直接照用，因为 $K$ 的常数控制不再适用。进一步的演算要重新估计控制系数的高频尾部。

## 习题

<div data-mb-exercise="para-02-01">

**2.1　常量的频移与有限余项。** 固定整数 $p$，证明 $f\mapsto e_p f$ 在每个 $\mathcal A^\gamma$ 上有界。再取 $a=e_1$、$\theta=e_1+e_7+e_{-5}$，求 $D_a(\theta)$，说明哪一个输入频率恰好不产生余项。

</div>

<div data-mb-exercise="para-02-02">

**2.2　算一个非零交换子。** 取 $a=e_1$、$\theta=e_1$、$\xi=e_6$。分别计算 $(a\theta)\circ\xi$、$a(\theta\circ\xi)$ 和 $C_a(\theta,\xi)$，并用 $r(k+p,\ell)-r(k,\ell)$ 再核对一次。

</div>

<div data-mb-exercise="para-02-03">

**2.3　控制表达是数据的一部分。** 对定理 2.2 的指数，设 $\theta=\xi=0$、$Z=1$、$w=0$。分别用 $a=0$ 和 $a=1$ 构造 $u$ 与 $u\diamond\xi$。再用第一章的单频逼近，说明这一组参考增强数据可以作为三角多项式数据的极限出现。

</div>

<div data-mb-exercise="para-02-04">

**2.4　低高权重介于零与一之间。** 保留 2.3 节的 $\theta_N,\xi_N$，将控制系数换为 $a(x)=\sin(2x)$。计算 $a\prec\theta$，再求 $(a\prec\theta_N)\xi_N$ 的极限及极限中 $\sin(2x)$ 的三角级数振幅。指出普通截断与增强逼近的差。

</div>

<div data-mb-exercise="para-02-05">

**2.5　较光滑余项的普通截断。** 设 $w\in\mathcal A^{2\alpha}$、$\xi\in\mathcal A^\beta$。令 $P_J$ 保留 $B_0,\ldots,B_J$ 的所有频率。证明即使 $P_J$ 在原范数下未必强收敛，$(P_J w)(P_J\xi)$ 仍在分布意义下收敛到 $w\prec\xi+\xi\prec w+w\circ\xi$。

</div>
