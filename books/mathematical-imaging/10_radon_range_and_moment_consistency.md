# 第十章　怎样判断一叠投影是否来自同一幅图

把每张投影上的读数求和，结果必须与角度无关：每次都在数同一幅图的总量。但总量一致还不够。比如，当一张投影略微左右错位，未必能从总量里看出问题。对读数乘上位置再求和，可以检验一级偏差；继续取更高次矩，就能把光滑快速衰减图像的全部相容条件写出来。

## 10.1 一维数据中的二维矩

沿用第八章的 Fourier 约定。用全周角度 $0\le\theta<2\pi$ 把候选投影记为 $g(\theta,s)$，角度周期延拓，$n_\theta=(\cos\theta,\sin\theta)$。称 $g$ 属于圆柱 Schwartz 类，如果它光滑且对任意非负整数 $a,b,N$，
$$
\sup_{\theta,s}(1+|s|)^N
 |\partial_\theta^a\partial_s^b g(\theta,s)|<\infty.
$$
定义第 $j$ 个投影矩 $M_j(\theta)=\int_{\mathbb R}s^j g(\theta,s)\,ds$。若 $g=Rf$ 且 $f$ 属于平面 Schwartz 类 $\mathcal S(\mathbb R^2)$，则 $g$ 属于上述圆柱类。事实上，对 $f(sn_\theta+t n_\theta^\perp)$ 作角、距求导只带来各阶空间导数乘上关于 $(s,t)$ 的多项式；高阶衰减可支配这些项并允许在积分中求导。积分沿 $t$ 的衰减仍可取到任意 $s$ 阶：用 $1+\sqrt{s^2+t^2}\gtrsim 1+|s|+|t|$，把衰减拆成 $(1+|s|)^{-N}(1+|t|)^{-2}$。

**命题 10.1（对径对称与矩条件）。** 若 $g=Rf$ 且 $f\in\mathcal S(\mathbb R^2)$，则
$$
g(\theta+\pi,s)=g(\theta,-s),\qquad
M_j(\theta)=P_j(n_\theta),\qquad
P_j(u)=\int_{\mathbb R^2}(x\cdot u)^j f(x)\,dx. \tag{10.1}
$$
$P_j$ 是次数 $j$ 的齐次多项式，允许为零。

**证明。** 第一式是同一条无向直线的两种法向参数化。第二式在投影坐标中写 $s=x\cdot n_\theta$，由 Fubini 和正交变换得出。展开 $(x\cdot u)^j$ 即见齐次性。

齐次性可以直接用角频率检验。函数 $M_j$ 是某个 $j$ 次齐次多项式在单位圆上的限制，当且仅当其 Fourier 频率都属于 $-j,-j+2,\ldots,j$。因为 $u_1+i u_2$ 与 $u_1-i u_2$ 是复坐标中的线性基，$j$ 次齐次多项式由二者总次 $j$ 的单项式张成；在单位圆上这些单项式正成为所列指数。由此也可见，$M_0$ 只能为常数，$M_1$ 只能有 $\pm1$ 模，$M_2$ 只能有 $0,\pm2$ 模。

**例题 10.2（居中读数并不保证相容）。** 令 $g(\theta,s)=(2+\cos 2\theta)e^{-s^2}$。它处处为正，满足对径对称，而且 $M_1\equiv0$，但 $M_0(\theta)=\sqrt\pi(2+\cos 2\theta)$ 不是常数。因此即便允许图像 $f$ 取负值，这个 $g$ 也不是一幅 Schwartz 图像的投影。

## 10.2 原点处为何恰好需要这些条件

对 $s$ 作 Fourier 变换，记 $G(\theta,\sigma)=\int e^{-i\sigma s}g(\theta,s)ds$。圆柱 Schwartz 条件经分部积分和微分得以保留：乘 $\sigma^q$ 可把 $q$ 次 $s$ 导数转到被积函数上，$\sigma$ 导数带来 $s$ 的幂，角导数保留原衰减。对径对称则给 $G(\theta+\pi,\sigma)=G(\theta,-\sigma)$。切片定理要求我们在非零频率上指定
$$
F(\rho n_\theta)=G(\theta,\rho),\qquad \rho>0.
$$
这个拼法在原点以外没有困难。真正的问题是，径向切片在频率原点能否组成一份光滑的二维 Taylor 展开。

**定理 10.3（Schwartz 投影的值域）。** 对圆柱 Schwartz 类数据 $g$，存在 $f\in\mathcal S(\mathbb R^2)$ 使 $Rf=g$，当且仅当 $g$ 具有（10.1）的对径对称，且每个 $M_j$ 都是某个 $j$ 次齐次多项式 $P_j$ 在单位圆上的限制。满足时 $f$ 唯一。

**证明。** 必要性已证。给定相容的数据，记第 $m$ 阶多项式
$$
T_m(\xi)=\sum_{j=0}^m\frac{(-i)^j}{j!}P_j(\xi).
$$
由 $\partial_\rho^j G(\theta,0)=(-i)^jP_j(n_\theta)$，对每个 $0\le a\le m$、每个 $b\ge0$，对 $\partial_\theta^b\partial_\rho^aG$ 在 $\rho=0$ 作 Taylor 展开到 $m-a$ 阶，得
$$
\partial_\rho^a\partial_\theta^b
  \big(G(\theta,\rho)-T_m(\rho n_\theta)\big)
       =O(\rho^{m+1-a})\qquad (0<\rho\le1),
$$
且角度上的常数统一，因为相关导数在紧圆柱上有界。将 $\partial_{\xi_1}=\cos\theta\,\partial_\rho-\sin\theta\,\rho^{-1}\partial_\theta$ 和 $\partial_{\xi_2}=\sin\theta\,\partial_\rho+\cos\theta\,\rho^{-1}\partial_\theta$ 反复代入。每个 $\ell$ 阶空间偏导是有限项之和，每项为光滑角系数乘 $\rho^{a-\ell}\partial_\rho^a\partial_\theta^b$，其中 $0\le a\le\ell$；这个幂次从 $\ell=1$ 开始按乘积法则归纳。因此 $F-T_m$ 的每个 $\ell\le m$ 阶空间偏导都是 $O(\rho^{m+1-\ell})$。

在原点设 $F(0)=P_0$。上一个估计说明 $F-T_m$ 及所写的导数可连续补为零，且确实是该延拓的偏导：按阶归纳，在原点取坐标差商时，分子为 $O(|h|^{m+1-\ell})$，对 $\ell\le m-1$ 除以 $h$ 仍趋于零。因 $m$ 任意，$F$ 处处光滑。对 $\rho\ge1$ 用同样的极坐标偏导公式和 $G$ 的快速衰减，$F$ 的任意阶导数也都快速衰减，故 $F\in\mathcal S(\mathbb R^2)$。

令 $f$ 为 $F$ 的二维 Fourier 逆变换。由第八章切片定理，$\widehat{Rf}(\theta,\sigma)=F(\sigma n_\theta)$，对正频率等于 $G(\theta,\sigma)$，对负频率由对径对称同样相等，零频率来自 $P_0$。一维 Fourier 逆变换得 $Rf=g$。最后，若有两个解，其 Fourier 变换在所有径向切片相同，故二者相等。

这里刻画的是有符号或复值图像在 Schwartz 类中的值域，不是对非负性或支撑半径的保证。有限阶矩是可用的排错条件，但只有在另有结构时，有限检查才足以把所有阶都覆盖。定理的经典来源可参阅 [Helgason，《The Radon Transform》，第一章](https://doi.org/10.1007/978-1-4757-1465-4)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 图像平移 $f_z(x)=f(x-z)$ 后，写出 $M_0,M_1,M_2$ 的变化公式。若 $f$ 实、有非零总量，怎样仅从 $M_1$ 读出使投影重新居中的平移？

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 已知候选数据的 $M_2$ 确由二次齐次多项式给出。用 $\theta=0,\pi/4,\pi/2$ 三个值表达图像的三个二阶空间矩，并写出预测 $M_2(3\pi/4)$ 的公式。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 给定任意整数 $m\ge0$，构造一个圆柱 Schwartz 类数据，具有对径对称且 $M_0,\ldots,M_{m-1}$ 相容，但 $M_m$ 不相容。可用 $e^{-s^2}$ 的 $m$ 阶导数。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 令 $g(\theta,s)=(A+B\cos 2\theta)\partial_s^2 e^{-s^2}$，其中 $A,B\in\mathbb R$。验证所有矩条件，再用切片定理给出一个由 $e^{-|x|^2}$ 的二阶导数组合而成的原图。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 假定 $g$ 属于圆柱 Schwartz 类并满足对径对称，且作为 $\theta$ 的函数只含 $|k|\le L$ 的 Fourier 模，$L\ge0$ 为整数。证明只须检查 $0\le j<L$ 的矩条件。$L=0$ 时结论意味着什么？

</div>
