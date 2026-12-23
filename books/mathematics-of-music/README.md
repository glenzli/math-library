# 音乐的数学

本书从具体例子进入音乐的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [纯五度为何不能绕十二次恰好回来](01_introduction_to_mathematics_of_music.md)
2. [近频率的两个音怎样产生有节奏的拍](02_musical_beats.md)
3. [基频相同的两个音为何听起来不同](03_harmonic_spectrum_timbre.md)
4. [房间的长宽怎样决定特别响的音](04_room_mode_two_dimensional.md)
5. [把几次鼓点尽量匀地放在一圈里](05_balanced_rhythms_and_cyclic_windows.md)
6. [两条鼓轨什么时候会撞拍](06_polyrhythm_alignment_and_fourier_periods.md)
7. [弦有弯曲刚度，八度为何会拉宽](07_stiff_strings_and_stretched_octaves.md)
8. [调一个音是在调一张音程网](08_interval_graphs_and_weighted_tuning.md)
9. [同样多的音程，为什么不是同一个和弦](09_pitch_class_intervals_and_autocorrelation.md)
10. [沿音级圆移动声部：前缀和的中位数](10_cyclic_voice_leading_and_prefix_medians.md)
11. [把八度切成几格，怎样给纯五度找最接近的一格](11_equal_octave_divisions_and_farey_fifths.md)
12. [音差被抹掉以后，五度与大三度怎样分担误差](12_syntonic_comma_and_weighted_meantone.md)
13. [同一句旋律弹得快慢不同，怎样把时间重新对齐](13_dynamic_time_warping_for_performances.md)
14. [漏音和装饰音，为什么不能都交给时间拉伸](14_sparse_score_alignment_with_affine_gaps.md)
15. [短时 Fourier 分帧与重叠相加重建](15_short_time_fourier_windows_and_overlap_synthesis.md)
16. [从相邻帧的相位差估计局部音高](16_phase_differences_and_local_pitch_frequency.md)
17. [基频谱线缺了，自相关还能认出多长的周期](17_missing_fundamental_and_autocorrelation_period.md)
18. [倒谱怎样把重复间隔同平滑包络分开](18_real_cepstrum_and_harmonic_envelopes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前六章从音律、拍和频谱走到房间模态与节奏。第七章在简支刚弦模型中比较非谐分音和不同八度匹配；第八章把多个相互牵制的目标音程放入一张加权图，分辨精确相容与最小二乘折衷。

第九章用循环自相关说明音程向量保留及丢失的信息；第十章将音级配对变成圆边上的净流，从中位数读出最小代价。

第十三章把同一旋律的两次录音按时间重排；第十四章区别重复配帧与真实漏音、加音，并把演奏速度限制放进对齐。
