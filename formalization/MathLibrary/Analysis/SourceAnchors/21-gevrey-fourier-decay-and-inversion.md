# #h-7f8370f3b9c16563 Fourier 归一化、频域矩和逆变换

令 $f\in C_c^\infty(\mathbb R)$，Fourier 变换采用
$$
 \widehat f(\xi)=\int_\mathbb R e^{-ix\xi}f(x)\,dx .
$$
反演具有常数 $1/(2\pi)$。对每个 $n\ge0$ 可作 $n$ 次分部积分而没有边界项，所以
$$
 |\xi|^n|\widehat f(\xi)|\le\|f^{(n)}\|_{L^1}.
$$
若 $f$ 支撑于固定紧区间，$L^1$ 范数由其支撑长度和全局导数上界控制。

定理 #h-96eaff0a01ab03bb（由 Gevrey 估计推出拉伸指数）：对 $s\ge1$，若 $f\in C_c^\infty(\mathbb R)$ 具有 Gevrey 阶 $s$ 的全局导数界，则存在 $C_1,c_1>0$，使
$$
 |\widehat f(\xi)|\le C_1\exp(-c_1|\xi|^{1/s})
 \qquad(\xi\in\mathbb R).
$$

**证明。** 设支撑包含在长度为 $L$ 的区间内，导数界为 $\|f^{(n)}\|_\infty\le CA^n(n!)^s$。分部积分给对 $\xi\ne0$，
$$
 |\widehat f(\xi)|\le LC\frac{A^n(n!)^s}{|\xi|^n}
 \le LC\left(\frac{An^s}{|\xi|}\right)^n\qquad(n\ge1).
$$
当 $|\xi|$ 足够大，记 $R=(|\xi|/(2A))^{1/s}\ge2$，取 $n=\lfloor R\rfloor$。则 $An^s/|\xi|\le1/2$，而 $n\ge R/2$。所以
$$
 |\widehat f(\xi)|\le LC\,2^{-n}
 \le LC\exp\left(-\frac{\log2}{2}
                 (2A)^{-1/s}|\xi|^{1/s}\right).
$$
在剩下的有界频率区间内使用 $\|\widehat f\|_\infty\le\|f\|_1$，增大前置常数即可将同一估计扩展至全实轴。证毕。

引理 #h-daa85f2065cb71d7（频域矩的统一阶乘界）：对 $c>0$ 和 $s\ge1$，存在常数 $C_2,A_2>0$，使所有整数 $n\ge0$ 满足
$$
 \int_\mathbb R|\xi|^n e^{-c|\xi|^{1/s}}\,d\xi
 \le C_2 A_2^n(n!)^s .
$$

**证明。** 把指数衰减因子分为两份。令 $r=|\xi|^{1/s}\ge0$，则对 $n\ge1$，
$$
 \sup_{\xi\in\mathbb R}
 |\xi|^n e^{-c|\xi|^{1/s}/2}
 =\sup_{r\ge0}r^{sn}e^{-cr/2}
 =\left(\frac{2sn}{ce}\right)^{sn}.
$$
利用 $n!\ge(n/e)^n$，该上界不超过 $(2s/c)^{sn}(n!)^s$。另一半衰减因子在实轴可积（换元 $r=|\xi|^{1/s}$ 后为多项式幂乘指数函数），其积分可吸收进 $C_2$。对 $n=0$ 无需优化，直接积分，也可用同一常数。证毕。

定理 #h-051176febeea237e（紧支撑的一维 Fourier 刻画）：设 $f\in L^1(\mathbb R)$ 且具有紧支撑。若它的 Fourier 变换满足
$$
 |\widehat f(\xi)|\le C e^{-c|\xi|^{1/s}},
 \qquad C,c>0,\quad s\ge1,
$$
则 $f$ 有一个光滑代表，具有全局 Gevrey 阶 $s$ 的导数界。故对紧支撑函数，这一 Fourier 条件与定理 33.1 的 Gevrey 阶 $s$ 条件等价（忽略零测集上的代表差）。

**证明。** 给定衰减使 $\widehat f$ 可积；对 $f\in L^1$ 的 Fourier 反演给连续函数
$$
 g(x)=\frac1{2\pi}\int_\mathbb R e^{ix\xi}\widehat f(\xi)\,d\xi
$$
且 $g=f$ 几乎处处。原函数在紧支撑之外几乎处处为零，而 $g$ 连续，所以 $g$ 在支撑之外处处为零。同样的衰减使 $|\xi|^n\widehat f(\xi)$ 对所有固定整数 $n$ 都绝对可积；由主导收敛逐阶对反演式求导，得到
$$
 g^{(n)}(x)=\frac1{2\pi}\int_\mathbb R
          (i\xi)^n e^{ix\xi}\widehat f(\xi)\,d\xi.
$$
取上确界并使用引理 33.2，便得到 $\|g^{(n)}\|_\infty\le(C/2\pi)C_2 A_2^n(n!)^s$。故 $g$ 属于所指定的全局阶。反向已由定理 33.1 证明。证毕。

推论 #h-d5e33d9b2afb7102（精确阶的频率指数）：对 $p>0$，第三十二章包形函数 $B_p(x)=F_p(x)F_p(1-x)$ 的 Fourier 变换满足某个
$$
 |\widehat B_p(\xi)|\le C e^{-c|\xi|^{p/(p+1)}},
$$
但是不能对于任何更大的 $\beta>p/(p+1)$ 满足统一的 $C'e^{-c'|\xi|^\beta}$ 型上界。

**证明。** $B_p$ 的 Gevrey 阶为 $1+1/p$，定理 33.1 直接给正向指数 $p/(p+1)$。若某个 $p/(p+1)<\beta\le1$ 的更快衰减成立，由定理 33.3，$B_p$ 就属于阶 $1/\beta<1+1/p$，与精确阶证明矛盾。若 $\beta>1$，该假设特别推出普通指数衰减（只需在 $|\xi|\ge1$ 用 $|\xi|^\beta\ge|\xi|$，再调整有界频率区间的常数），迫使 $B_p$ 恒为零，又矛盾。证毕。
