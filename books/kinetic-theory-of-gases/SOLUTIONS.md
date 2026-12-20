# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由定义 1.2 的式（1.1），法向速度为 $a$ 和 $3a$ 的分子分别贡献 $\nu a/4$ 和 $3\nu a/4$ 的通量。两种负法向速度都不入射。总通量为 $\nu a$，所以入射分子中法向速度为 $3a$ 的比例为
$$
\frac{3\nu a/4}{\nu a}=\frac34.
$$
两类入射分子的单次法向冲量分别为 $2ma$ 和 $6ma$。将冲量与对应通量相乘后相加，得到
$$
P(\boldsymbol n)=
(2ma)\frac{\nu a}{4}+(6ma)\frac{3\nu a}{4}
=5\rho a^2.
$$
体相中的 $V_n$ 与 $-V_n$ 同分布，且 $\mathbb E[V_n^2]=(a^2+9a^2+a^2+9a^2)/4=5a^2$，有限。因此命题 1.3 的式（1.3）也给出 $P(\boldsymbol n)=5\rho a^2$。体相中两种正法向速度等可能，并不意味着它们在碰撞中等可能。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 设 $\boldsymbol n$ 为任意单位法向。每对相反的速度等可能，故 $V_n$ 与 $-V_n$ 同分布。逐项计算得
$$
\mathbb E[V_n^2]
=\frac{2a^2}{6}\sum_{i=1}^3(\boldsymbol e_i\cdot\boldsymbol n)^2
=\frac{a^2}{3},
$$
最后一步使用 $\boldsymbol n$ 为单位向量。二阶矩有限，所以由命题 1.3 的式（1.3），每个法向的压强都是 $\rho a^2/3$。

取一个将 $\boldsymbol e_1$ 转到 $(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的旋转 $R$。随机向量 $RV$ 取值 $a(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的概率为 $1/6$，而 $V$ 取该值的概率为零。因此 $RV$ 与 $V$ 不同分布，不满足定义 1.5。这个例子反驳了“所有方向上的压强相同，就能推出体相速度律各向同性”的逆推。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 例题 1.9 已验证速度律各向同性且有有限二阶矩。由命题 1.6 的投影结论，对任意单位法向，$V_n$ 都与 $V_1$ 同分布，密度为 $f_\sigma$。按式（1.1），法向速度超过 $b\ge 0$ 的入射通量为
$$
\nu\int_b^\infty x f_\sigma(x)\,dx
=\nu\sigma^2 f_\sigma(b),
$$
其中用了 $xf_\sigma(x)=-\sigma^2 f_\sigma'(x)$ 和 $f_\sigma(x)\to 0$。令 $b=0$，得到总入射通量 $\nu\sigma/\sqrt{2\pi}$。把两项通量相除，得到按碰撞取样时法向速度超过 $b$ 的概率
$$
\frac{f_\sigma(b)}{f_\sigma(0)}
=e^{-b^2/(2\sigma^2)}.
$$

入射速度为 $x>0$ 时，壁面所得法向冲量是 $2mx$。用入射通量归一化，一次碰撞的平均法向冲量为
$$
2m\frac{\int_0^\infty x^2 f_\sigma(x)\,dx}
        {\int_0^\infty x f_\sigma(x)\,dx}
=2m\frac{\sigma^2/2}{\sigma/\sqrt{2\pi}}
=m\sigma\sqrt{2\pi}.
$$
分子中的半轴积分由 $f_\sigma$ 的偶性及例题 1.9 的二阶矩计算得到。把平均冲量乘以总通量，得到 $P=m\nu\sigma^2=\rho\sigma^2$，与例题 1.9 一致。

若 $\sigma=0$，总通量和压强仍有定义，且都为零。此时没有碰撞可供取样，因而按碰撞取样的概率和每次碰撞的平均冲量都没有定义。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 例题 1.9 的联合密度 $g(v)$ 只依赖于 $|v|$。对任意 $0\le c<d$，将 $g$ 在 $c<|v|<d$ 的球壳内积分。球坐标的角度积分给出因子 $4\pi$，径向的体积因子为 $s^2\,ds$。因此 $S$ 在 $s>0$ 上的密度为
$$
h(s)=4\pi s^2(2\pi\sigma^2)^{-3/2}e^{-s^2/(2\sigma^2)}
=\sqrt{\frac{2}{\pi}}\frac{s^2}{\sigma^3}e^{-s^2/(2\sigma^2)},
$$
在 $s\le 0$ 可取为零。用 $t=s^2/(2\sigma^2)$ 换元，有 $s^3\,ds=2\sigma^4 t\,dt$，所以
$$
\mathbb E[S]
=\int_0^\infty sh(s)\,ds
=2\sigma\sqrt{\frac{2}{\pi}}\int_0^\infty te^{-t}\,dt
=\sigma\sqrt{\frac{8}{\pi}}.
$$
最后一个积分等于 $1$，可用原函数 $-(t+1)e^{-t}$ 求值。

例题 1.9 给出 $\mathbb E[S^2]=3\sigma^2$。在式（1.5）中用均速的平方代替速率的二阶矩，所得压强与真值之比为
$$
\frac{(\mathbb E[S])^2}{\mathbb E[S^2]}=\frac{8}{3\pi}<1.
$$
这个低估来自取平均与平方的次序：$S$ 不是常量，因而它的方差严格为正。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 概率之和为 $3\sum_{k=1}^\infty4^{-k}=3(1/4)/(1-1/4)=1$。旋转保持球面面积，故 $RU$ 与 $U$ 同分布。给定 $S=2^k a$ 后，由独立性，$V$ 的分布就是 $2^k a\,U$ 的分布，仍然旋转不变。对所有 $k$ 按其概率加权，说明 $V$ 满足定义 1.5。

因为 $|U|=1$，所以 $|V_n|\le S$，而
$$
\mathbb E[S]=3a\sum_{k=1}^\infty 2^{-k}=3a.
$$
由式（1.1），总入射通量不超过 $\nu\mathbb E[S]=3\nu a$，因而有限。

压强要用的是正向法向速度的**二阶**积分。对 $U$ 可以使用命题 1.6 的纯数学结论，因为 $U$ 各向同性且 $\mathbb E[|U|^2]=1$。沿任意单位法向，$U_n=U\cdot\boldsymbol n$ 与 $-U_n$ 同分布，且 $\mathbb E[U_n^2]=1/3$，所以 $\mathbb E[(U_n)_+^2]=1/6$。由独立性并按 $S$ 的取值求和，
$$
\mathbb E[(V_n)_+^2]
=\sum_{k=1}^\infty (3\cdot4^{-k})(2^ka)^2\,\frac16
=\sum_{k=1}^\infty\frac{a^2}{2}
=\infty.
$$
此处能用命题 1.3 的式（1.2），因为法向速度的绝对一阶矩有限。它表明压强积分发散。另一方面，$\mathbb E[|V|^2]=\mathbb E[S^2]=\sum_{k=1}^\infty 3a^2=\infty$，所以不能对 $V$ 使用命题 1.6 的有限二阶矩压强结论。这个速度律虽有有限的碰撞次数通量，却不属于有限压强模型。

</div>
