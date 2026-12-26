# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1.** $D=0$，$N_m$ 是乘 $m$。所以 $H^0=A$，阶为 $r$；正偶数次为 $A/mA$，奇数次为 $A[m]=\{a:ma=0\}$。若 $c=\gcd(m,r)$，则 $mA$ 在 $\mathbb Z/r\mathbb Z$ 中恰为 $c$ 的倍数组成的子群，而被 $m$ 杀掉的元素恰为 $r/c$ 的倍数。故正偶数次与奇数次都为阶 $c$ 的循环群，前者由 $1$ 的商类生成，后者由 $r/c$ 的类生成。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2.** 在 $A$ 上 $D=-2$、$N_2=0$。$\ker D=\{0,4\}$，故 $H^0$ 是该子群。$DA=\{0,2,4,6\}$、$\ker N_2=A$，故 $H^1=A/\{0,2,4,6\}\simeq\mathbb Z/2\mathbb Z$。$N_2A=0$，故 $H^2=\{0,4\}\simeq\mathbb Z/2\mathbb Z$。这两个结果同阶，但一个来自奇偶商，另一个来自固定子群。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3.** 上循环等式为 $f(hk)=f(h)+h f(k)$。先取 $h=k=1$ 得 $f(1)=0$，再逐次取 $k=g$，得 $f(g^i)=\sum_{j=0}^{i-1}g^j a$，特别 $i=m$ 给 $N_m a=0$。反向若 $N_m a=0$，同一前缀求和公式对 $0\le i<m$ 定义 $f$。把两个前缀拼接时，若指数和达到 $m$，去掉的一整周期贡献 $N_m a=0$，且 $g^m$ 作用为恒等，故仍满足上循环公式。上边界来自 $b\in A$，在 $g$ 的值为 $gb-b$，恰遍历 $(g-1)A$。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4.** $2-g-g^2=-(g-1)-(g^2-1)=(g-1)(-2-g)$。若 $u$ 是另一个原像，则 $u-(-2-g)$ 被 $g-1$ 杀掉，由群环的循环差分描述，这个差的三个系数必须相同。因此全部解是 $u=-2-g+n(1+g+g^2)$，$n\in\mathbb Z$。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5.** 群环上的 $\ker(g-1)=\mathbb Z N_m$，亦是 $N_m A$；$\ker N_m=\ker\epsilon=(g-1)A$。所以 $H^0=\mathbb Z N_m$，其余全为零。平凡整数模的 $D=0,N_m=m$，故虽也有 $H^0\simeq\mathbb Z$，正偶数次却是 $\mathbb Z/m\mathbb Z$，奇数次为零。对 $m=1$，正偶数次这个商也为零。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1.** 平凡作用下 $H^2(C_3,A)=A/3A$，而 $3A=\{0,3\}$，这个商为阶 $3$ 的循环群。$H^2(C_6,A)=A/6A=A$。膨胀送 $a+3A$ 到 $2a$，因为 $2(3A)=0$，这是取值于 $\{0,2,4\}$ 的单射。去 $C_{18}$ 的相对倍数是 $6$，膨胀乘 $6$，在 $A$ 里恒为零。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2.** 有限层的 $H^1(C_m,\mathbb Q/\mathbb Z)$ 是 $(\mathbb Q/\mathbb Z)[m]$。膨胀在一次没有乘数，恰为子群包含。它们的并是 $\mathbb Q/\mathbb Z$，故这也是连续的 $H^1$。连续 $H^2$ 可由定理 2.3 的 $\widehat{\mathbb Z}$ 计算知为零；也可直接看到每个有限层的 $H^2$ 是 $(\mathbb Q/\mathbb Z)/m(\mathbb Q/\mathbb Z)=0$，因为乘 $m$ 满射。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3.** 有限层为 $H^2(C_m,\mathbb Z)=\mathbb Z/m\mathbb Z$，从 $m$ 到 $md$ 的膨胀把 $a\bmod m$ 送成 $da\bmod md$。用 $a\bmod m\mapsto a/m+\mathbb Z$ 将每层嵌入 $\mathbb Q/\mathbb Z$；膨胀后的 $da/(md)$ 恰仍为 $a/m$。于是直极限识别为这些子群的并，即整个 $\mathbb Q/\mathbb Z$。系数 $\mathbb Z$ 不挠，所以它不在定理 2.3 的消失范围内。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4.** 由引理 2.2 的构造，取 $m$ 使 $f$ 可下降为 $C_m$ 上取值在 $A_m$ 的函数。它是上循环，因为膨胀到 $G$ 的上链映射是单射。令 $a\in A_m$ 为其上同调类在周期分解中选取的代表；因 $A$ 挠，取 $d\ge1$ 使 $da=0$。取 $n=md$，命题 2.1 表明在二次上膨胀由乘 $d$ 实现，所以在 $C_n$ 的类为零，按定义所膨胀的函数是上边界。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5.** 若 $m\mid n$，由 Frobenius 的 $m$ 次固定推出 $n$ 次固定。若有包含，维数的域塔公式给出 $n=[k_n:k_m]m$，故 $m\mid n$。再设 $g=\gcd(m,n)$。对交集中任意元素，Frobenius 的 $m$、$n$ 次幂都固定它；Frobenius 在代数闭包上是自同构（每个元素都落在某个 Frobenius 双射的有限层内），所以其负整数次幂也可用。用 Bézout 恒等式把 $g$ 写成 $m,n$ 的整数线性组合，即知该元素被 $g$ 次幂固定，故在 $k_g$ 内。反向由 $g$ 分别整除 $m,n$ 得到。

</div>
