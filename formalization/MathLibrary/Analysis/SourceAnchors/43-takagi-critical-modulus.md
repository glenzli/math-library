# #h-2d7e2aca1dc38655 Takagi 函数的临界连续模

设 $\rho(t)=\operatorname{dist}(t,\mathbb Z)$，这是周期为 $1$、取值在 $[0,1/2]$ 的三角波。定义
$$
 T(x)=\sum_{j=0}^\infty 2^{-j}\rho(2^j x),\qquad 0\le x\le1.
 \tag{41.1}
$$

记 $\omega_T(h)=\sup\{|T(x)-T(y)|:x,y\in[0,1],\ |x-y|\le h\}$。

定理 #h-d4c5bef4afb3242c（连续模的上下界）：对 $0<h\le1/2$，有
$$
 \frac{h}{2}\log_2(1/h)\le \omega_T(h)
       \le h\bigl(\log_2(1/h)+2\bigr).
 \tag{41.3}
$$
所以 $T$ 不是 Lipschitz 函数，但满足每个固定指数 $0<\alpha<1$ 的 Hölder 界。

**证明。** 距离函数 $\rho$ 是 $1$-Lipschitz，缩放 $x\mapsto2^j x$ 与乘 $2^{-j}$ 抵消，所以每一项对相距至多 $h$ 的两点贡献的差至多是 $h$。取 $N=\lfloor\log_2(1/h)\rfloor$，前 $N$ 项合计至多 $Nh$，剩余项的振幅差合计至多 $\sum_{j=N}^\infty 2^{-j-1}=2^{-N}\le2h$。这给上界。

在 $x=2^{-n}$，若 $0\le j<n$，有 $2^jx=2^{j-n}\le1/2$，所以第 $j$ 项恰为 $2^{-n}$；若 $j\ge n$，第 $j$ 项为零。故 $T(2^{-n})=n2^{-n}$。对给定 $h$，取 $n$ 使 $2^{-n}\le h<2^{-n+1}$，则 $2^{-n}>h/2$，且 $n\ge\log_2(1/h)$。比较 $0$ 与 $2^{-n}$ 两点即得下界。比值 $\omega_T(h)/h$ 因而无界，而对每个 $\alpha<1$，$h^{1-\alpha}\log(1/h)$ 在 $(0,1/2]$ 上有界，所以上界又给每个这样的 Hölder 条件。

习题 #h-f8c0cbc1cd2ffc6b（Takagi 函数的显式 Hölder 常数）：对固定 $0<\alpha<1$，写出一个显式常数 $C_\alpha$，使 $\omega_T(h)\le C_\alpha h^\alpha$ 对所有 $h\in(0,1]$ 成立。再说明为何无论如何选择常数，都不能在 $\alpha=1$ 时成立。

解答 #h-52139e6b40117922（对应 @h-f8c0cbc1cd2ffc6b）：**41.4** 当 $0<h\le1/2$，设 $t=\log(1/h)$，则
$$
 h^{1-\alpha}\log_2(1/h)
   =\frac{t e^{-(1-\alpha)t}}{\log 2}
   \le \frac1{e(1-\alpha)\log 2}.
$$
最后一步可对 $t\ge0$ 的函数求导，其最大点是 $t=1/(1-\alpha)$。由式（41.3）可取 $C_\alpha=2+1/(e(1-\alpha)\log2)$。对 $h>1/2$，$0\le T\le1$，从而 $\omega_T(h)\le1\le2h^\alpha$，同一常数也足够。若 $\alpha=1$，则 $\omega_T(2^{-n})/2^{-n}\ge n$，不可能找到有限常数。
