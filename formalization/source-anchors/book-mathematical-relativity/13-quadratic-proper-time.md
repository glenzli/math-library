# #h-4898596de6bfa17e 二次曲线的固有时与严格比较

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/02_timelike_curves_and_proper_time.md`。

习题 #h-fb6f0f2553dca97c（二次曲线的固有时）：设 $\gamma(s)=(s,s^2/4)$，$0\le s\le1$。验证它是未来指向类时曲线，求其固有时，并给出与同端点直线段固有时的精确比较。

解答 #h-1abd41fee948ad7b（对应 @h-fb6f0f2553dca97c）：导数为 $(1,s/2)$，在给定区间上 $|s/2|\le1/2<1$。固有时积分为 $\int_0^1\sqrt{1-s^2/4}\,ds$。置 $r=s/2$，原函数可写成 $r\sqrt{1-r^2}+\arcsin r$，在 $s=0,1$ 代值得 $\pi/6+\sqrt3/4$。同端点位移为 $(1,1/4)$，直线段固有时为 $\sqrt{15}/4$。按 @h-d7975e971a28b052，取等必须有 $x=s/4$，而在 $s=1/2$，实际 $x=1/16$。因此二次曲线的固有时严格小于直线段的固有时。
