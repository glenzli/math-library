# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1.** 有 $zxx\longrightarrow xzx+yx\longrightarrow x^2z+xy+yx$。最后三个词都不含 $zx$。唯一规则的左边非空且其末字母 $x$ 不等于首字母 $z$，所以没有真自重叠；包含只有同一规则同一位置的平凡情况，左边没有另一个词可供包含。因此定理 1.2 适用，所得完全归约结果唯一。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2.** $zxy$ 作为整段归约为零，作为带左前缀 $z$ 的 $xy$ 归约为 $zx$，因此包含差可取 $-zx$。词 $zx$ 不含 $xy$ 或 $zxy$，是不可约词。但合成差在理想中，所以 $zx$ 的像为零；不可约词的像包含零向量，不可能组成基。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3.** 先归约左边得到 $xyzz+xzz$，在两项中分别归约原 $zz$ 的位置，得到 $xyy+xy$。先归约右边得到 $yxy$，接着把开头 $yx$ 换成 $xy+x$，也得到 $xyy+xy$。这里恒等来自乘法对和的双线性，不需要假定别处的重叠已经解决。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4.** 在 $y<x$ 下有 $yx<xy$，规则合法；$xy$ 的末字母与首字母不同，不会与自己真重叠。定理 1.2 给出避开 $xy$ 的词为基。有一个 $x$ 出现后，若后面还出现 $y$，第一次出现这样的 $y$ 就给出相邻的 $xy$；因此这些词恰为 $y^a x^b$。商中两生成元交换，送它们到两个交换不定元所得同态将这组基送到多项式单项式基，故为同构。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5.** 重叠词是 $xxx,yxx,yyx,yyy$。对 $xxx$，两条路都先到 $xx$ 再到 $x$；对 $yxx$，两条都到 $yx$ 再到 $y$；对 $yyx$，先左边得零，先右边得 $yy$ 后也为零；对 $yyy$，两边立即为零。不存在非平凡包含。避开三个左边的词只有 $1,x,y,xy$：唯一合法二字母词 $xy$ 无法继续加第三个字母。由定理 1.2 得这四个基元。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1.** 词 $xyx$ 的两种结果是 $\alpha x^2$ 与 $\beta x^2$，因此 $(\alpha-\beta)x^2$ 属于原理想；因 $\alpha-\beta\ne0$，可添 $xx\to0$。重叠 $xxx,xxy,xyx,yxx$ 的两条路均因 $xx\to0$ 化为零，对 $yxy$ 两路均得 $\alpha\beta x$；故基仍为 $\{y^j:j\ge0\}\cup\{x\}$。现在 $f(y)x=f(\beta)x$，$x f(y)=f(\alpha)x$。若 $f+a x$ 与 $y$ 交换，则 $a(\alpha-\beta)x=0$，故 $a=0$。再要求与 $x$ 交换，得 $f(\alpha)=f(\beta)$，中心为 $k+(y-\alpha)(y-\beta)k[y]$。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2.** 原规则的重叠只有 $xyx$ 与 $yxy$。前者两路都得 $\alpha x^2$，后者两路都得 $\alpha^2x$，没有包含，因此无需添规则。避开 $xy,yx$ 的词恰为空词及纯正次幂 $x^i,y^j$（$i,j\ge1$）。它们的像是基，特别 $x^2\ne0$。$xy=yx=\alpha x$ 使两生成元交换，因此整个代数交换。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3.** 将两个上三角矩阵相乘，其对角项是 $f(0)g(0)$、$f(1)g(1)$，右上项是 $f(0)b+a g(1)$，恰与正文正规形乘法一致。单位映到 $(1,I_2)$；若像为零，其第一分量给 $f=0$，右上角再给 $a=0$，故单射。像恰是第一分量为 $f$、矩阵两对角项分别为 $f(0)$、$f(1)$ 且右上角任意的有序对。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4.** 若 $f+a x$ 可逆，映到商 $k[y]$ 后的 $f$ 必须可逆，故为非零常数 $c$。反过来，由 $x^2=0$ 且 $c$ 与 $x$ 交换，直接相乘验证 $(c+a x)^{-1}=c^{-1}-c^{-2}a x$。这列出了所有单位及其唯一逆的正规形。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5.** $h(0)=h(1)=0$，故 $hx=xh=0$；又 $h$ 本身中心，所以 $(h)=hA=h k[y]$。它与 $kx$ 的交为零，故 $x$ 的像仍非零。第二个分量的上三角矩阵映射核正是这个理想：矩阵为零等价于 $a=0$ 且 $f$ 在零、一两点同为零，后者等价于 $h$ 整除 $f$。矩阵映射是满射，因为仿射多项式可任选这两个点的值，而 $a$ 任意。因此诱导同构 $A/(h)\cong\operatorname{UT}_2(k)$。

</div>
